import ShiftedOOF.Phi
import ShiftedOOF.Staircase

set_option linter.style.header false

/-!
# §6 (bounds) and §8 (further results): image of `Φ`, `|E^B| = |SOOT^can|`, shifted reverse
excited diagrams, type D
-/

namespace ShiftedOOF

open Finset Filter Topology

/-! ## Proposition (prop:bounds) -/

theorem part_anti_fu (la : SP) {i j : ℕ} (hij : i ≤ j) : la.part j ≤ la.part i := by
  rcases Nat.lt_or_ge j la.len with hj | hj
  · rcases Nat.eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (SP.part_lt la h hj).le
  · have : la.part j = 0 := by
      simp only [SP.part, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by unfold SP.len at hj; omega)]; rfl
    omega

/-- Iterated `lem_diag_b`: along the main diagonal `T(i,0)` grows by at least one per row. -/
theorem diag_gap_fu {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) (h0 : ∀ i : Fin μ.parts.length, 0 < μ.parts.get i) :
    ∀ d (i j : Fin μ.parts.length), i.val + d = j.val →
      (T ⟨i, ⟨0, h0 i⟩⟩).1.val + d ≤ (T ⟨j, ⟨0, h0 j⟩⟩).1.val := by
  intro d
  induction d with
  | zero => intro i j h; rw [show i = j from Fin.ext (by omega)]; simp
  | succ d ih =>
    intro i j h
    have hk : i.val + d < μ.parts.length := by omega
    have h1 := ih i ⟨i.val + d, hk⟩ rfl
    have h2 := lem_diag_b μ T hT ⟨i.val + d, hk⟩ j (by simp; omega) 0 (h0 _) (h0 j)
    simp only [Filling.absv] at h2
    omega

theorem bounds_upper_fu (la μ : SP) (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL la μ.parts) (hpos : ∀ u, 1 ≤ factor la.toStrictPart.lam T u) :
    ∏ u, factor la.toStrictPart.lam T u ≤
      (∏ i ∈ range μ.len, (la.part i : ℚ)) *
        ∏ u ∈ (SP.cells μ).filter (fun u => 0 < u.2), ((la.part 0 : ℚ) + u.2) := by
  classical
  have hM : IsMSTP T := by
    have := Finset.mem_of_mem_filter _ hT
    simpa [MSTP] using this
  have h0 : ∀ i : Fin μ.parts.length, 0 < μ.parts.get i := fun i => μ.pos _ (List.get_mem _ _)
  have hnn : ∀ u, 0 ≤ factor la.toStrictPart.lam T u := fun u => zero_le_one.trans (hpos u)
  have hlam : ∀ r, (la.toStrictPart.lam r : ℚ) ≤ la.part 0 := by
    intro r; simp only [SP.toStrictPart]; exact_mod_cast part_anti_fu la (Nat.zero_le _)
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun u : Cell _ _ => content u = 0)]
  apply mul_le_mul _ _ (prod_nonneg fun u _ => hnn u)
    (prod_nonneg fun i _ => by positivity)
  · -- diagonal cells
    have hdiag : ∏ i : Fin μ.parts.length, factor la.toStrictPart.lam T ⟨i, ⟨0, h0 i⟩⟩ =
        ∏ u ∈ univ.filter (fun u : Cell μ.parts.length (fun i => μ.parts.get i) =>
        content u = 0), factor la.toStrictPart.lam T u := by
      apply Finset.prod_bij (fun i _ => (⟨i, ⟨0, h0 i⟩⟩ : Cell _ _))
      · intro i _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · intro i _ j _ h; exact (Sigma.mk.inj_iff.1 h).1
      · rintro ⟨i, ⟨t, ht⟩⟩ hu
        have hu' : t = 0 := (Finset.mem_filter.1 hu).2
        subst hu'
        exact ⟨i, mem_univ _, rfl⟩
      · intro i _; rfl
    have hlen : μ.len = μ.parts.length := rfl
    rw [← hdiag, ← Finset.prod_range_reflect (fun i => (la.part i : ℚ)) μ.len,
      ← Fin.prod_univ_eq_prod_range (fun i => (la.part (μ.len - 1 - i) : ℚ)) μ.len]
    apply Finset.prod_le_prod₀ (fun i _ => hnn _)
    intro i _
    -- the diagonal factor is `λ_{r}` with `r - 1 ≥ ℓ - 1 - i`
    have hfac : factor la.toStrictPart.lam T ⟨i, ⟨0, h0 i⟩⟩ =
        (la.part (la.len - (T ⟨i, ⟨0, h0 i⟩⟩).1.val - 1) : ℚ) := by
      simp [factor, content, SP.toStrictPart, Filling.r]
    rw [hfac]
    have hl : 0 < μ.parts.length := by have := i.isLt; omega
    have g1 := diag_gap_fu μ T hM h0 (μ.parts.length - 1 - i.val) i
      ⟨μ.parts.length - 1, by omega⟩ (by simp; omega)
    have g2 := (T ⟨⟨μ.parts.length - 1, by omega⟩, ⟨0, h0 _⟩⟩).1.isLt
    exact_mod_cast part_anti_fu la (by omega)
  · -- off-diagonal cells
    have hoff : ∏ u ∈ univ.filter (fun u : Cell μ.parts.length (fun i => μ.parts.get i) =>
          ¬ content u = 0), ((la.part 0 : ℚ) + content u) =
        ∏ u ∈ (SP.cells μ).filter (fun u => 0 < u.2), ((la.part 0 : ℚ) + u.2) := by
      apply Finset.prod_bij (fun u _ => (u.1.val, u.2.val))
      · rintro ⟨i, t⟩ hu
        have hu' : ¬ t.val = 0 := (Finset.mem_filter.1 hu).2
        have ht : t.val < μ.parts.get i := t.isLt
        have hp : μ.part i.val = μ.parts.get i := getD_eq_get' _ _ i.isLt
        have hp0 := part_anti_fu μ (Nat.zero_le i.val)
        simp only [SP.cells, mem_filter, mem_product, mem_range, SP.len]
        refine ⟨⟨⟨i.isLt, by omega⟩, by omega⟩, by omega⟩
      · rintro ⟨i, t⟩ _ ⟨j, s⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have : i = j := Fin.ext h1
        subst this
        have : t = s := Fin.ext h2
        subst this; rfl
      · rintro ⟨a, b⟩ hab
        simp only [SP.cells, mem_filter, mem_product, mem_range, SP.len] at hab
        obtain ⟨⟨⟨ha, -⟩, hb⟩, hb0⟩ := hab
        have hp : μ.part a = μ.parts.get ⟨a, ha⟩ := getD_eq_get' _ _ ha
        refine ⟨⟨⟨a, ha⟩, ⟨b, by show b < μ.parts.get ⟨a, ha⟩; rw [← hp]; exact hb⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_iff_ne_zero.1 hb0⟩
      · intro u _; rfl
    rw [← hoff]
    refine Finset.prod_le_prod₀ (fun u _ => hnn u) (fun u _ => ?_)
    have := hlam (T.r u)
    unfold factor
    split_ifs <;> push_cast <;> linarith [(by positivity : (0 : ℚ) ≤ content u)]


/-- **Proposition (prop:bounds)(a).** Universal two-sided bounds. -/
theorem prop_bounds_a (la μ : SP) (h : μ.Subset la) :
    (SP.g la SP.empty : ℚ) / la.size.descFactorial μ.size * SP.sootCard la μ ≤ SP.g la μ ∧
      (SP.g la μ : ℚ) ≤ (SP.g la SP.empty : ℚ) / la.size.descFactorial μ.size * SP.sootCard la μ *
        (∏ i ∈ range μ.len, (la.part i : ℚ)) *
        ∏ u ∈ (SP.cells μ).filter (fun u => 0 < u.2), ((la.part 0 : ℚ) + u.2) := by
  obtain ⟨hA, hpos⟩ := theorem_A_full la μ h
  have hK : (0 : ℚ) ≤ (SP.g la SP.empty : ℚ) / la.size.descFactorial μ.size := by positivity
  have hcard : (SP.sootCard la μ : ℚ) = ∑ _T ∈ SP.SOOTL la μ.parts, (1 : ℚ) := by
    simp [SP.sootCard]
  constructor
  · rw [hA, hcard]
    apply mul_le_mul_of_nonneg_left _ hK
    apply Finset.sum_le_sum
    intro T hT
    calc (1 : ℚ) = ∏ _u : Cell μ.parts.length (fun i => μ.parts.get i), (1 : ℚ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun u _ => hpos T hT u)
  · rw [hA, mul_assoc, mul_assoc, hcard, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hK
    apply Finset.sum_le_sum
    intro T hT
    rw [one_mul]
    exact bounds_upper_fu la μ T hT (hpos T hT)

/-! ### Proposition (prop:bounds)(b): elementary symmetric sums and limits -/

/-- `e_k` of the values `f x`, `x ∈ s`. -/
noncomputable def Esum_fu (f : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard k, ∏ x ∈ A, f x

theorem Esum_zero_fu (f : ℕ → ℝ) (s : Finset ℕ) : Esum_fu f s 0 = 1 := by
  simp [Esum_fu]

theorem Esum_empty_fu (f : ℕ → ℝ) (k : ℕ) : Esum_fu f ∅ (k + 1) = 0 := by
  unfold Esum_fu
  rw [Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]

theorem Esum_insert_fu (f : ℕ → ℝ) (s : Finset ℕ) (x : ℕ) (hx : x ∉ s) (k : ℕ) :
    Esum_fu f (insert x s) (k + 1) = Esum_fu f s (k + 1) + f x * Esum_fu f s k := by
  classical
  unfold Esum_fu
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro C hC
    have hxC : x ∉ C := fun h => hx ((Finset.mem_powersetCard.1 hC).1 h)
    rw [Finset.prod_insert hxC]
  · intro C hC C' hC' h
    have hxC : x ∉ C := fun h => hx ((Finset.mem_powersetCard.1 hC).1 h)
    have hxC' : x ∉ C' := fun h => hx ((Finset.mem_powersetCard.1 hC').1 h)
    have := congrArg (fun D => D.erase x) h
    simpa [Finset.erase_insert hxC, Finset.erase_insert hxC'] using this
  · rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hB
    exact hx ((Finset.mem_powersetCard.1 hA).1 (Finset.mem_insert_self x C))

theorem Esum_nonneg_fu (f : ℕ → ℝ) (s : Finset ℕ) (hf : ∀ x ∈ s, 0 ≤ f x) (k : ℕ) :
    0 ≤ Esum_fu f s k := by
  apply Finset.sum_nonneg
  intro A hA
  exact Finset.prod_nonneg fun x hx => hf x ((Finset.mem_powersetCard.1 hA).1 hx)

theorem pow_bernoulli_fu (p f : ℝ) (hp : 0 ≤ p) (hf : 0 ≤ f) (k : ℕ) :
    p ^ (k + 1) + (k + 1) * f * p ^ k ≤ (p + f) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (p + f) * (p ^ (k + 1) + (k + 1) * f * p ^ k) ≤ (p + f) * (p + f) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have key : (p + f) * (p ^ (k + 1) + (k + 1) * f * p ^ k) =
        p ^ (k + 1 + 1) + ((k : ℝ) + 1 + 1) * f * p ^ (k + 1) + (k + 1) * f ^ 2 * p ^ k := by ring
    have h2 : (0 : ℝ) ≤ (k + 1) * f ^ 2 * p ^ k := by positivity
    have h3 : (p + f) * (p + f) ^ (k + 1) = (p + f) ^ (k + 1 + 1) := by ring
    push_cast
    linarith

theorem pow_sub_le_fu (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (k : ℕ) :
    c ^ (k + 1) - a ^ (k + 1) ≤ (k + 1) * (c - a) * c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : 0 ≤ c := ha.trans hac
    have h1 : a ^ (k + 1) ≤ c ^ (k + 1) := pow_le_pow_left₀ ha hac _
    have e : c ^ (k + 1 + 1) - a ^ (k + 1 + 1) =
        c * (c ^ (k + 1) - a ^ (k + 1)) + a ^ (k + 1) * (c - a) := by ring
    have h2 : c * (c ^ (k + 1) - a ^ (k + 1)) ≤ c * ((k + 1) * (c - a) * c ^ k) :=
      mul_le_mul_of_nonneg_left ih hc
    have h3 : a ^ (k + 1) * (c - a) ≤ c ^ (k + 1) * (c - a) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e2 : c * ((k + 1) * (c - a) * c ^ k) + c ^ (k + 1) * (c - a) =
        ((k : ℝ) + 1 + 1) * (c - a) * c ^ (k + 1) := by ring
    push_cast
    linarith

theorem Esum_upper_fu (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Finset ℕ) :
    ∀ k, Esum_fu f s k * k.factorial ≤ (∑ x ∈ s, f x) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [Esum_zero_fu]
    | succ k => simp [Esum_empty_fu]
  | insert x s hx ih =>
    intro k
    cases k with
    | zero => simp [Esum_zero_fu]
    | succ k =>
      rw [Esum_insert_fu f s x hx, Finset.sum_insert hx, Nat.factorial_succ]
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [Nat.factorial_succ] at h1
      have hp : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x _ => hf x
      have hb := pow_bernoulli_fu (∑ x ∈ s, f x) (f x) hp (hf x) k
      have h3 : (k + 1 : ℝ) * f x * (Esum_fu f s k * k.factorial) ≤
          (k + 1 : ℝ) * f x * (∑ x ∈ s, f x) ^ k :=
        mul_le_mul_of_nonneg_left h2 (by have := hf x; positivity)
      push_cast at h1 ⊢
      have e : f x + ∑ x ∈ s, f x = ∑ x ∈ s, f x + f x := add_comm _ _
      rw [e]
      nlinarith

theorem Esum_lower_fu (f : ℕ → ℝ) (F : ℝ) (hF : 0 ≤ F) (s : Finset ℕ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ F) :
    ∀ k : ℕ, (max (∑ x ∈ s, f x - (k : ℝ) * F) 0) ^ k ≤ Esum_fu f s k * k.factorial := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [Esum_zero_fu]
    | succ k =>
      have : max ((0 : ℝ) - ((k + 1 : ℕ) : ℝ) * F) 0 = 0 := by
        apply max_eq_right
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * F := by positivity
        linarith
      rw [Finset.sum_empty, this, Esum_empty_fu]; simp
  | insert x s hx ih =>
    have hfs : ∀ y ∈ s, 0 ≤ f y ∧ f y ≤ F := fun y hy => hf y (Finset.mem_insert_of_mem hy)
    have hfx := hf x (Finset.mem_insert_self x s)
    intro k
    cases k with
    | zero => simp [Esum_zero_fu]
    | succ k =>
      rw [Esum_insert_fu f s x hx, Finset.sum_insert hx, Nat.factorial_succ]
      have h1 := ih hfs (k + 1)
      have h2 := ih hfs k
      rw [Nat.factorial_succ] at h1
      set p := ∑ x ∈ s, f x with hp
      set a := max (p - ((k + 1 : ℕ) : ℝ) * F) 0 with ha
      set b := max (p - (k : ℝ) * F) 0 with hb
      set c := max (f x + p - ((k + 1 : ℕ) : ℝ) * F) 0 with hc
      have ha0 : 0 ≤ a := le_max_right _ _
      have hb0 : 0 ≤ b := le_max_right _ _
      have hc0 : 0 ≤ c := le_max_right _ _
      have hcb : c ≤ b := by
        apply max_le _ hb0
        have : f x + p - ((k + 1 : ℕ) : ℝ) * F ≤ p - (k : ℝ) * F := by push_cast; linarith [hfx.2]
        exact this.trans (le_max_left _ _)
      have hcaf : c ≤ a + f x := by
        apply max_le
        · have : p - ((k + 1 : ℕ) : ℝ) * F ≤ a := le_max_left _ _
          linarith
        · linarith [hfx.1]
      -- `c^{k+1} ≤ a^{k+1} + (k+1) f b^k`
      have key : c ^ (k + 1) ≤ a ^ (k + 1) + (k + 1) * f x * b ^ k := by
        rcases le_total c a with hca | hac
        · have h3 : c ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hc0 hca _
          have h4 : (0 : ℝ) ≤ (k + 1) * f x * b ^ k := by have := hfx.1; positivity
          linarith
        · have h3 := pow_sub_le_fu a c ha0 hac k
          have h4 : c ^ k ≤ b ^ k := pow_le_pow_left₀ hc0 hcb _
          have h5 : (k + 1 : ℝ) * (c - a) * c ^ k ≤ (k + 1) * f x * b ^ k := by
            apply mul_le_mul _ h4 (by positivity) (by have := hfx.1; positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          linarith
      have h6 : (k + 1 : ℝ) * f x * b ^ k ≤ (k + 1 : ℝ) * f x * (Esum_fu f s k * k.factorial) :=
        mul_le_mul_of_nonneg_left h2 (by have := hfx.1; positivity)
      push_cast at h1 ⊢
      nlinarith

/-! Limits of the rational functions of `m` that occur. `N_m = m(m+1)/2`. -/

open Filter Topology in
theorem tendsto_quad_fu (a b c a' b' c' : ℝ) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) ^ 2 + b * m + c) / (a' * (m : ℝ) ^ 2 + b' * m + c')) atTop
      (𝓝 (a / a')) := by
  have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (P := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (Q := Polynomial.C a' * Polynomial.X ^ 2 + Polynomial.C b' * Polynomial.X + Polynomial.C c')
    (by rw [Polynomial.degree_quadratic ha, Polynomial.degree_quadratic ha'])
  rw [Polynomial.leadingCoeff_quadratic ha, Polynomial.leadingCoeff_quadratic ha'] at h
  have h2 := h.comp tendsto_natCast_atTop_atTop
  refine h2.congr (fun m => ?_)
  simp

/-- `N_m - i` as a real number. -/
noncomputable def Nm_fu (m : ℕ) : ℝ := (m : ℝ) * (m + 1) / 2

open Filter Topology in
theorem tendsto_ratio_fu (c : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ => ∏ i ∈ range k, ((Nm_fu m + c * m) / (Nm_fu m - i))) atTop (𝓝 1) := by
  have : (1 : ℝ) = ∏ _i ∈ range k, (1 : ℝ) := by simp
  rw [this]
  apply tendsto_finsetProd
  intro i _
  have h := tendsto_quad_fu (1 / 2) (1 / 2 + c) 0 (1 / 2) (1 / 2) (-(i : ℝ)) (by norm_num) (by norm_num)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  refine h.congr (fun m => ?_)
  unfold Nm_fu
  congr 1 <;> ring

open Filter Topology in
theorem tendsto_small_fu (a : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ => (1 / (m : ℝ)) * ∏ i ∈ range k, (((m : ℝ) * (m + a)) / (Nm_fu m - i)))
      atTop (𝓝 0) := by
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ range k, (((m : ℝ) * (m + a)) / (Nm_fu m - i))) atTop
      (𝓝 (∏ _i ∈ range k, (2 : ℝ))) := by
    apply tendsto_finsetProd
    intro i _
    have h := tendsto_quad_fu 1 a 0 (1 / 2) (1 / 2) (-(i : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
    refine h.congr (fun m => ?_)
    unfold Nm_fu
    congr 1 <;> ring
  have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := h0.mul hprod
  rwa [zero_mul] at this

/-! Tableau side: `S(m) = ∑_{T ∈ SOOT(δ_m/μ)} ∏_u factor`, split by the set of large letters. -/

theorem stair_factor_fu (μ : SP) (m : ℕ)
    (T : Filling (SP.staircase m).len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL (SP.staircase m) μ.parts) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (1 : ℚ) ≤ factor (SP.staircase m).toStrictPart.lam T u ∧
      ((T u).1.val : ℚ) + 1 - μ.part 0 ≤ factor (SP.staircase m).toStrictPart.lam T u ∧
      factor (SP.staircase m).toStrictPart.lam T u ≤ ((T u).1.val : ℚ) + 1 + μ.part 0 := by
  have hc := content_lt_part0 μ u
  have hk := ((mem_soot_staircase m _ T).1 hT).2 u
  have hcq : (content u : ℚ) < μ.part 0 := by exact_mod_cast hc
  have hkq : (content u : ℚ) ≤ (T u).1.val := by exact_mod_cast hk
  have h0 : (0 : ℚ) ≤ content u := by positivity
  have h1 : (0 : ℚ) ≤ ((T u).1.val : ℚ) := by positivity
  unfold factor
  rw [lam_r_staircase]
  push_cast
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- The weight of a tableau, as a real number. -/
noncomputable def wR_fu (μ : SP) (m : ℕ)
    (T : Filling (SP.staircase m).len μ.parts.length (fun i => μ.parts.get i)) : ℝ :=
  ∏ u, ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ)

theorem card_cells_fu (μ : SP) :
    (univ : Finset (Cell μ.parts.length (fun i => μ.parts.get i))).card = μ.size := by
  have := sum_get_eq_size μ
  simpa [Fintype.card_sigma] using this

theorem wR_bounds_fu (μ : SP) (m : ℕ)
    (T : Filling (SP.staircase m).len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL (SP.staircase m) μ.parts) :
    0 ≤ wR_fu μ m T ∧ wR_fu μ m T ≤ ((m : ℝ) + μ.part 0) ^ μ.size := by
  have hnn : ∀ u, (0 : ℝ) ≤ ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) := by
    intro u
    have := (stair_factor_fu μ m T hT u).1
    have h2 : ((1 : ℚ) : ℝ) ≤ ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2; linarith
  refine ⟨Finset.prod_nonneg fun u _ => hnn u, ?_⟩
  unfold wR_fu
  calc ∏ u, ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ)
      ≤ ∏ _u : Cell μ.parts.length (fun i => μ.parts.get i), ((m : ℝ) + μ.part 0) := by
        apply Finset.prod_le_prod₀ (fun u _ => hnn u)
        intro u _
        have := (stair_factor_fu μ m T hT u).2.2
        have h2 : ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) ≤
            ((((T u).1.val : ℚ) + 1 + μ.part 0 : ℚ) : ℝ) := by exact_mod_cast this
        have h3 : (T u).1.val < m := lt_of_lt_of_eq (T u).1.isLt (staircase_len m)
        have h4 : (((T u).1.val : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h3
        push_cast at h2
        linarith
    _ = ((m : ℝ) + μ.part 0) ^ μ.size := by rw [Finset.prod_const, card_cells_fu]

theorem wR_kpart_fu (μ : SP) (m : ℕ)
    (T : Filling (SP.staircase m).len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL (SP.staircase m) μ.parts)
    (hc : (bigSet (μ.part 0 - 1) T).card = μ.size) :
    ∏ x ∈ bigSet (μ.part 0 - 1) T, ((x : ℝ) + 1 - μ.part 0) ≤ wR_fu μ m T ∧
      wR_fu μ m T ≤ ∏ x ∈ bigSet (μ.part 0 - 1) T, ((x : ℝ) + 1 + μ.part 0) := by
  classical
  have hsub : bigSet (μ.part 0 - 1) T ⊆ univ.image fun u => (T u).1.val := Finset.filter_subset _ _
  have hle : (univ.image fun u => (T u).1.val).card ≤ μ.size := by
    rw [← card_cells_fu μ]; exact Finset.card_image_le
  have himg : bigSet (μ.part 0 - 1) T = univ.image fun u => (T u).1.val :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hle)
  have hinj : Set.InjOn (fun u => (T u).1.val)
      ↑(univ : Finset (Cell μ.parts.length (fun i => μ.parts.get i))) := by
    apply Finset.card_image_iff.1
    rw [← himg, hc, card_cells_fu]
  have hge : ∀ u, μ.part 0 - 1 ≤ (T u).1.val := by
    intro u
    have : (T u).1.val ∈ bigSet (μ.part 0 - 1) T := by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    exact (mem_bigSet.1 this).1
  have hprod : ∀ G : ℕ → ℝ, ∏ x ∈ bigSet (μ.part 0 - 1) T, G x = ∏ u, G (T u).1.val := by
    intro G
    rw [himg, Finset.prod_image]
    intro x hx y hy hxy
    exact hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy
  have hnn : ∀ u, (0 : ℝ) ≤ ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) := by
    intro u
    have := (stair_factor_fu μ m T hT u).1
    have h2 : ((1 : ℚ) : ℝ) ≤ ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2; linarith
  rw [hprod, hprod]
  unfold wR_fu
  constructor
  · apply Finset.prod_le_prod₀
    · intro u _
      have := hge u
      have h2 : (μ.part 0 : ℝ) ≤ ((T u).1.val : ℝ) + 1 := by exact_mod_cast (by omega : μ.part 0 ≤ (T u).1.val + 1)
      linarith
    · intro u _
      have := (stair_factor_fu μ m T hT u).2.1
      have h2 : ((((T u).1.val : ℚ) + 1 - μ.part 0 : ℚ) : ℝ) ≤
          ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      linarith
  · apply Finset.prod_le_prod₀ (fun u _ => hnn u)
    intro u _
    have := (stair_factor_fu μ m T hT u).2.2
    have h2 : ((factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) ≤
        ((((T u).1.val : ℚ) + 1 + μ.part 0 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith

theorem bigSet_maps_fu (μ : SP) (m : ℕ)
    (T : Filling (SP.staircase m).len μ.parts.length (fun i => μ.parts.get i)) :
    bigSet (μ.part 0 - 1) T ⊆ Ico (μ.part 0 - 1) m := by
  intro x hx
  obtain ⟨h1, u, rfl⟩ := mem_bigSet.1 hx
  have h3 : (T u).1.val < m := lt_of_lt_of_eq (T u).1.isLt (staircase_len m)
  exact mem_Ico.2 ⟨h1, h3⟩

open Classical in
theorem kpart_sum_fu (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) :
    (cmu μ μ.size : ℝ) * Esum_fu (fun x => (x : ℝ) + 1 - μ.part 0) (Ico (μ.part 0 - 1) m) μ.size ≤
        ∑ T ∈ (SP.SOOTL (SP.staircase m) μ.parts).filter
          (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size), wR_fu μ m T ∧
      ∑ T ∈ (SP.SOOTL (SP.staircase m) μ.parts).filter
          (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size), wR_fu μ m T ≤
        (cmu μ μ.size : ℝ) * Esum_fu (fun x => (x : ℝ) + 1 + μ.part 0) (Ico (μ.part 0 - 1) m) μ.size := by
  set S := SP.SOOTL (SP.staircase m) μ.parts with hS
  set SK := S.filter (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size) with hSK
  have hmaps : ∀ T ∈ SK, bigSet (μ.part 0 - 1) T ∈ (Ico (μ.part 0 - 1) m).powersetCard μ.size := by
    intro T hT
    rw [hSK, mem_filter] at hT
    exact mem_powersetCard.2 ⟨bigSet_maps_fu μ m T, hT.2⟩
  have hfib : ∀ A ∈ (Ico (μ.part 0 - 1) m).powersetCard μ.size,
      SK.filter (fun T => bigSet (μ.part 0 - 1) T = A) =
        S.filter (fun T => bigSet (μ.part 0 - 1) T = A) := by
    intro A hA
    rw [hSK, Finset.filter_filter]
    apply Finset.filter_congr
    intro T _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact (mem_powersetCard.1 hA).2, h⟩
  have hcard : ∀ A ∈ (Ico (μ.part 0 - 1) m).powersetCard μ.size,
      (S.filter (fun T => bigSet (μ.part 0 - 1) T = A)).card = cmu μ μ.size := by
    intro A hA
    rw [hS, stair_fiber_card μ hμ m hm A (mem_powersetCard.1 hA).1, (mem_powersetCard.1 hA).2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun T => wR_fu μ m T)]
  unfold Esum_fu
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro A hA
    rw [hfib A hA]
    calc (cmu μ μ.size : ℝ) * ∏ x ∈ A, ((x : ℝ) + 1 - μ.part 0)
        = ∑ _T ∈ S.filter (fun T => bigSet (μ.part 0 - 1) T = A),
            ∏ x ∈ A, ((x : ℝ) + 1 - μ.part 0) := by
          rw [Finset.sum_const, hcard A hA, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun T hT => by
          rw [mem_filter] at hT
          have := (wR_kpart_fu μ m T hT.1 (by rw [hT.2]; exact (mem_powersetCard.1 hA).2)).1
          rw [hT.2] at this
          exact this)
  · apply Finset.sum_le_sum
    intro A hA
    rw [hfib A hA]
    calc ∑ T ∈ S.filter (fun T => bigSet (μ.part 0 - 1) T = A), wR_fu μ m T
        ≤ ∑ _T ∈ S.filter (fun T => bigSet (μ.part 0 - 1) T = A),
            ∏ x ∈ A, ((x : ℝ) + 1 + μ.part 0) := Finset.sum_le_sum (fun T hT => by
          rw [mem_filter] at hT
          have := (wR_kpart_fu μ m T hT.1 (by rw [hT.2]; exact (mem_powersetCard.1 hA).2)).2
          rw [hT.2] at this
          exact this)
      _ = _ := by rw [Finset.sum_const, hcard A hA, nsmul_eq_mul]

theorem part0_le_size_fu (μ : SP) (hμ : 0 < μ.len) : μ.part 0 ≤ μ.size := by
  obtain ⟨p, rest, hp⟩ : ∃ p rest, μ.parts = p :: rest := List.exists_cons_of_length_pos hμ
  simp [SP.part, SP.size, hp]

open Classical in
theorem rest_card_fu (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) :
    ((SP.SOOTL (SP.staircase m) μ.parts).filter
        (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size)).card ≤
      (∑ j ∈ Icc 1 (μ.size - 1), cmu μ j) * m ^ (μ.size - 1) := by
  have ha := part0_pos μ hμ
  have hk1 : 1 ≤ μ.size := Nat.succ_le_of_lt (lt_of_lt_of_le ha (part0_le_size_fu μ hμ))
  set S := SP.SOOTL (SP.staircase m) μ.parts with hS
  set SK := S.filter (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size) with hSK
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size)
  have hmaps : ∀ T ∈ SK, bigSet (μ.part 0 - 1) T ∈ (Ico (μ.part 0 - 1) m).powersetCard μ.size := by
    intro T hT
    rw [hSK, mem_filter] at hT
    exact mem_powersetCard.2 ⟨bigSet_maps_fu μ m T, hT.2⟩
  have hSKc : SK.card = (m - μ.part 0 + 1).choose μ.size * cmu μ μ.size := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun T hT => Finset.mem_coe.2 (hmaps T (Finset.mem_coe.1 hT)))]
    rw [Finset.sum_congr rfl (g := fun _ => cmu μ μ.size)]
    · rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico, smul_eq_mul,
        show m - (μ.part 0 - 1) = m - μ.part 0 + 1 by omega]
    · intro A hA
      rw [hSK, Finset.filter_filter]
      have hc := stair_fiber_card μ hμ m hm A (mem_powersetCard.1 hA).1
      rw [(mem_powersetCard.1 hA).2] at hc
      rw [← hc]
      congr 1
      apply Finset.filter_congr
      intro T _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact (mem_powersetCard.1 hA).2, h⟩
  have hbin := thm_stpoly_binom μ hμ m hm
  unfold SP.sootCard at hbin
  have hI : Icc 1 μ.size = insert μ.size (Icc 1 (μ.size - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega)] at hbin
  have hrest : (S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size)).card =
      ∑ j ∈ Icc 1 (μ.size - 1), cmu μ j * (m - μ.part 0 + 1).choose j := by
    have h1 : SK.card + (S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size)).card =
        S.card := hsplit
    rw [hSKc, hbin] at h1
    linarith
  rw [hrest, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [mem_Icc] at hj
  apply Nat.mul_le_mul_left
  calc (m - μ.part 0 + 1).choose j ≤ (m - μ.part 0 + 1) ^ j := Nat.choose_le_pow _ _
    _ ≤ m ^ j := Nat.pow_le_pow_left (by omega) j
    _ ≤ m ^ (μ.size - 1) := Nat.pow_le_pow_right (by omega) hj.2

theorem sum_range_lin_fu (m : ℕ) (c : ℝ) :
    ∑ x ∈ range m, ((x : ℝ) + c) = (m : ℝ) * (m - 1) / 2 + c * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

open Classical in
/-- The two-sided estimate of `S(m)`. -/
theorem S_bounds_fu (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) :
    (cmu μ μ.size : ℝ) * (max (Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m) 0) ^ μ.size /
        μ.size.factorial ≤ ∑ T ∈ SP.SOOTL (SP.staircase m) μ.parts, wR_fu μ m T ∧
      ∑ T ∈ SP.SOOTL (SP.staircase m) μ.parts, wR_fu μ m T ≤
        (cmu μ μ.size : ℝ) * (Nm_fu m + μ.part 0 * m) ^ μ.size / μ.size.factorial +
          ((∑ j ∈ Icc 1 (μ.size - 1), cmu μ j : ℕ) : ℝ) *
            ((m : ℝ) ^ (μ.size - 1) * ((m : ℝ) + μ.part 0) ^ μ.size) := by
  have ha := part0_pos μ hμ
  have haR : (1 : ℝ) ≤ μ.part 0 := by exact_mod_cast ha
  have hmR : (μ.part 0 : ℝ) ≤ m := by exact_mod_cast hm
  have hfac : (0 : ℝ) < μ.size.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc0 : (0 : ℝ) ≤ cmu μ μ.size := by positivity
  set S := SP.SOOTL (SP.staircase m) μ.parts with hS
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun T => (bigSet (μ.part 0 - 1) T).card = μ.size) (fun T => wR_fu μ m T)
  have hk := kpart_sum_fu μ hμ m hm
  -- the rest
  have hrest0 : 0 ≤ ∑ T ∈ S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size),
      wR_fu μ m T :=
    Finset.sum_nonneg fun T hT => (wR_bounds_fu μ m T (Finset.mem_of_mem_filter _ hT)).1
  have hrest1 : ∑ T ∈ S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size),
      wR_fu μ m T ≤ ((∑ j ∈ Icc 1 (μ.size - 1), cmu μ j : ℕ) : ℝ) *
        ((m : ℝ) ^ (μ.size - 1) * ((m : ℝ) + μ.part 0) ^ μ.size) := by
    have h1 := Finset.sum_le_card_nsmul
      (S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size)) (fun T => wR_fu μ m T)
      (((m : ℝ) + μ.part 0) ^ μ.size)
      (fun T hT => (wR_bounds_fu μ m T (Finset.mem_of_mem_filter _ hT)).2)
    rw [nsmul_eq_mul] at h1
    have h2 : ((S.filter (fun T => ¬ (bigSet (μ.part 0 - 1) T).card = μ.size)).card : ℝ) ≤
        ((∑ j ∈ Icc 1 (μ.size - 1), cmu μ j : ℕ) : ℝ) * (m : ℝ) ^ (μ.size - 1) := by
      exact_mod_cast rest_card_fu μ hμ m hm
    have h3 : (0 : ℝ) ≤ ((m : ℝ) + μ.part 0) ^ μ.size := by positivity
    calc _ ≤ _ := h1
      _ ≤ (((∑ j ∈ Icc 1 (μ.size - 1), cmu μ j : ℕ) : ℝ) * (m : ℝ) ^ (μ.size - 1)) *
          ((m : ℝ) + μ.part 0) ^ μ.size := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  -- `e_k` bounds
  have hup : Esum_fu (fun x => (x : ℝ) + 1 + μ.part 0) (Ico (μ.part 0 - 1) m) μ.size ≤
      (Nm_fu m + μ.part 0 * m) ^ μ.size / μ.size.factorial := by
    rw [le_div_iff₀ hfac]
    refine (Esum_upper_fu _ (fun x => by positivity) _ _).trans ?_
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by positivity)
    calc ∑ x ∈ Ico (μ.part 0 - 1) m, ((x : ℝ) + 1 + μ.part 0)
        ≤ ∑ x ∈ range m, ((x : ℝ) + 1 + μ.part 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; rw [mem_Ico] at hx; exact mem_range.2 hx.2
          · intro x _ _; positivity
      _ = Nm_fu m + μ.part 0 * m := by
          have e : ∀ x ∈ range m, ((x : ℝ) + 1 + μ.part 0) = (x : ℝ) + (1 + μ.part 0) :=
            fun x _ => add_assoc _ _ _
          rw [Finset.sum_congr rfl e, sum_range_lin_fu]
          unfold Nm_fu; ring
  have hlo : (max (Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m) 0) ^ μ.size / μ.size.factorial ≤
      Esum_fu (fun x => (x : ℝ) + 1 - μ.part 0) (Ico (μ.part 0 - 1) m) μ.size := by
    rw [div_le_iff₀ hfac]
    have hf : ∀ x ∈ Ico (μ.part 0 - 1) m,
        0 ≤ (x : ℝ) + 1 - μ.part 0 ∧ (x : ℝ) + 1 - μ.part 0 ≤ m := by
      intro x hx
      rw [mem_Ico] at hx
      have h1 : (μ.part 0 : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast (by omega : μ.part 0 ≤ x + 1)
      have h2 : (x : ℝ) + 1 ≤ m := by exact_mod_cast hx.2
      constructor <;> linarith
    refine le_trans ?_ (Esum_lower_fu _ (m : ℝ) (by positivity) _ hf μ.size)
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le_max _ le_rfl
    have hp : ∑ x ∈ Ico (μ.part 0 - 1) m, ((x : ℝ) + 1 - μ.part 0) =
        ((m : ℝ) - μ.part 0 + 1) * ((m : ℝ) - μ.part 0) / 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hb : ((μ.part 0 - 1 : ℕ) : ℝ) = (μ.part 0 : ℝ) - 1 := by
        rw [Nat.cast_sub ha]; simp
      have e : ∀ y ∈ range (m - (μ.part 0 - 1)),
          (((μ.part 0 - 1 + y : ℕ) : ℝ) + 1 - μ.part 0) = (y : ℝ) + 0 := by
        intro y _
        rw [Nat.cast_add, hb]; ring
      rw [Finset.sum_congr rfl e, sum_range_lin_fu]
      have hM : ((m - (μ.part 0 - 1) : ℕ) : ℝ) = (m : ℝ) - μ.part 0 + 1 := by
        rw [Nat.cast_sub (by omega), hb]; ring
      rw [hM]; ring
    rw [hp]
    unfold Nm_fu
    nlinarith [mul_nonneg (sub_nonneg.2 haR) (le_trans zero_le_one haR)]
  constructor
  · rw [← hsplit]
    have h1 : (cmu μ μ.size : ℝ) * (max (Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m) 0) ^ μ.size /
        μ.size.factorial ≤ (cmu μ μ.size : ℝ) *
          Esum_fu (fun x => (x : ℝ) + 1 - μ.part 0) (Ico (μ.part 0 - 1) m) μ.size := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlo hc0
    linarith [hk.1]
  · rw [← hsplit]
    have h1 : (cmu μ μ.size : ℝ) *
        Esum_fu (fun x => (x : ℝ) + 1 + μ.part 0) (Ico (μ.part 0 - 1) m) μ.size ≤
        (cmu μ μ.size : ℝ) * (Nm_fu m + μ.part 0 * m) ^ μ.size / μ.size.factorial := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hup hc0
    linarith [hk.2]

/-! The squeeze. -/

theorem staircase_size_fu (m : ℕ) : (SP.staircase m).size * 2 = m * (m + 1) := by
  have h : ∀ m : ℕ, (List.range' 1 m).sum * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range'_concat, List.sum_append, add_mul, ih]; simp; ring
  simp only [SP.size, SP.staircase, List.sum_reverse]
  exact h m

theorem subset_staircase_fu (μ : SP) (m : ℕ) (hm : μ.part 0 ≤ m) : μ.Subset (SP.staircase m) := by
  have key : ∀ i, i < μ.len → μ.part i + i ≤ m := by
    intro i hi
    have := strict_gap μ.parts μ.strict (k := 0) (i := i) (Nat.zero_le _) hi
    simp only [SP.part] at hm ⊢
    omega
  have hpos : ∀ i, i < μ.len → 0 < μ.part i := by
    intro i hi
    simp only [SP.part]
    rw [getD_eq_get' _ i hi]
    exact μ.pos _ (List.get_mem _ _)
  refine ⟨?_, fun i => ?_⟩
  · rw [staircase_len]
    by_contra hc
    have h1 := key m (by omega)
    have h2 := hpos m (by omega)
    omega
  · by_cases hi : i < μ.len
    · have h1 := key i hi
      have h2 := hpos i hi
      rw [staircase_part m i (by omega)]
      omega
    · have : μ.part i = 0 := by
        simp only [SP.part, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by unfold SP.len at hi; omega)]; rfl
      omega

open Filter Topology in
/-- **Proposition (prop:bounds)(b)**, first limit. -/
theorem bounds_b_first_fu (μ : SP) (hμ : 0 < μ.len) :
    Tendsto (fun m : ℕ => (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty) atTop
      (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) := by
  classical
  have ha := part0_pos μ hμ
  have hk1 : 1 ≤ μ.size := Nat.succ_le_of_lt (lt_of_lt_of_le ha (part0_le_size_fu μ hμ))
  have hfac : (0 : ℝ) < μ.size.factorial := by exact_mod_cast Nat.factorial_pos _
  set c0 : ℝ := (cmu μ μ.size : ℝ) with hc0
  set K : ℝ := ((∑ j ∈ Icc 1 (μ.size - 1), cmu μ j : ℕ) : ℝ) with hK
  have hc0' : c0 / μ.size.factorial = 2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial := by
    rw [hc0, cmu_top μ hμ]; push_cast; ring
  rw [← hc0']
  have hlo : Tendsto (fun m : ℕ => c0 / μ.size.factorial *
      ∏ i ∈ range μ.size, ((Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m) / (Nm_fu m - i))) atTop
      (𝓝 (c0 / μ.size.factorial)) := by
    have := (tendsto_ratio_fu (-((μ.part 0 : ℝ) + μ.size)) μ.size).const_mul (c0 / μ.size.factorial)
    rwa [mul_one] at this
  have hhi : Tendsto (fun m : ℕ => c0 / μ.size.factorial *
      ∏ i ∈ range μ.size, ((Nm_fu m + (μ.part 0 : ℝ) * m) / (Nm_fu m - i)) +
      K * ((1 / (m : ℝ)) * ∏ i ∈ range μ.size, (((m : ℝ) * (m + μ.part 0)) / (Nm_fu m - i)))) atTop
      (𝓝 (c0 / μ.size.factorial)) := by
    have h1 := (tendsto_ratio_fu (μ.part 0 : ℝ) μ.size).const_mul (c0 / μ.size.factorial)
    have h2 := (tendsto_small_fu (μ.part 0 : ℝ) μ.size).const_mul K
    have := h1.add h2
    rwa [mul_one, mul_zero, add_zero] at this
  -- the pointwise estimates, for large `m`
  have hev : ∀ᶠ m : ℕ in atTop,
      c0 / μ.size.factorial *
        ∏ i ∈ range μ.size, ((Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m) / (Nm_fu m - i)) ≤
        (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty ∧
      (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty ≤
        c0 / μ.size.factorial *
          ∏ i ∈ range μ.size, ((Nm_fu m + (μ.part 0 : ℝ) * m) / (Nm_fu m - i)) +
        K * ((1 / (m : ℝ)) * ∏ i ∈ range μ.size, (((m : ℝ) * (m + μ.part 0)) / (Nm_fu m - i))) := by
    filter_upwards [eventually_ge_atTop (2 * (μ.part 0 + μ.size) + 1)] with m hm0
    have hm : μ.part 0 ≤ m := by omega
    have hmk : μ.size + 1 ≤ m := by omega
    have hmR : ((2 * (μ.part 0 + μ.size) + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm0
    push_cast at hmR
    have hm1 : (1 : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ (μ.part 0 : ℝ) + μ.size := by positivity
      linarith
    have hNm : (m : ℝ) ≤ Nm_fu m := by unfold Nm_fu; nlinarith
    -- the denominator
    have hn : ((SP.staircase m).size : ℝ) = Nm_fu m := by
      have := staircase_size_fu m
      have h2 : (((SP.staircase m).size * 2 : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) := by rw [this]
      push_cast at h2
      unfold Nm_fu; linarith
    have hkn : μ.size ≤ (SP.staircase m).size := by
      have : (μ.size : ℝ) ≤ (SP.staircase m).size := by
        rw [hn]
        have : ((μ.size + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmk
        push_cast at this; linarith
      exact_mod_cast this
    have hD : (((SP.staircase m).size.descFactorial μ.size : ℕ) : ℝ) =
        ∏ i ∈ range μ.size, (Nm_fu m - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega), hn]
    have hdi : ∀ i ∈ range μ.size, 0 < Nm_fu m - i := by
      intro i hi
      rw [mem_range] at hi
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ μ.size := by exact_mod_cast hi
      have h2 : ((μ.size + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmk
      push_cast at h1 h2
      linarith
    have hDpos : 0 < ∏ i ∈ range μ.size, (Nm_fu m - i) := Finset.prod_pos hdi
    -- Theorem A
    have hsub := subset_staircase_fu μ m hm
    have thA := (theorem_A_full (SP.staircase m) μ hsub).1
    have hg0 : (0 : ℝ) < SP.g (SP.staircase m) SP.empty := by exact_mod_cast g_pos _ _
    have hS : ((∑ T ∈ SP.SOOTL (SP.staircase m) μ.parts,
        ∏ u, factor (SP.staircase m).toStrictPart.lam T u : ℚ) : ℝ) =
        ∑ T ∈ SP.SOOTL (SP.staircase m) μ.parts, wR_fu μ m T := by
      rw [Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [Rat.cast_prod]; rfl
    have hratio : (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty =
        (∑ T ∈ SP.SOOTL (SP.staircase m) μ.parts, wR_fu μ m T) /
          ∏ i ∈ range μ.size, (Nm_fu m - i) := by
      have h1 := congrArg (fun q : ℚ => (q : ℝ)) thA
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at h1
      rw [hS, hD] at h1
      rw [h1]
      field_simp
    have hb := S_bounds_fu μ hμ m hm
    have hx : 0 ≤ Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m := by
      have e : Nm_fu m + (-((μ.part 0 : ℝ) + μ.size)) * m =
          (m : ℝ) * ((m : ℝ) + 1 - 2 * ((μ.part 0 : ℝ) + μ.size)) / 2 := by unfold Nm_fu; ring
      rw [e]
      have : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1 - 2 * ((μ.part 0 : ℝ) + μ.size)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hprod : ∀ x : ℝ, ∏ i ∈ range μ.size, (x / (Nm_fu m - i)) =
        x ^ μ.size / ∏ i ∈ range μ.size, (Nm_fu m - i) := by
      intro x
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [hratio, hprod, hprod, hprod]
    constructor
    · rw [max_eq_left hx] at hb
      have h1 := div_le_div_of_nonneg_right hb.1 hDpos.le
      refine le_trans (le_of_eq ?_) h1
      field_simp
      rw [hc0]; ring
    · have h1 := div_le_div_of_nonneg_right hb.2 hDpos.le
      refine le_trans h1 (le_of_eq ?_)
      have hm0' : (m : ℝ) ≠ 0 := by linarith
      have e : (m : ℝ) ^ μ.size = (m : ℝ) ^ (μ.size - 1) * m := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      rw [mul_pow, e]
      field_simp
      rw [hc0, hK]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun m h => h.1) (hev.mono fun m h => h.2)

open Filter Topology in
/-- **Proposition (prop:bounds)(b)**, second limit (from `thm_stpoly`). -/
theorem bounds_b_second_fu (μ : SP) (hμ : 0 < μ.len) :
    Tendsto (fun m : ℕ => (SP.sootCard (SP.staircase m) μ : ℝ) / (m : ℝ) ^ μ.size) atTop
      (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) := by
  obtain ⟨P, hdeg, hlead, -, hP⟩ := thm_stpoly μ hμ
  have hP0 : P ≠ 0 := by
    intro h
    have := part0_pos μ hμ
    have hk1 : 1 ≤ μ.size := Nat.succ_le_of_lt (lt_of_lt_of_le this (part0_le_size_fu μ hμ))
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (P := P.map (algebraMap ℚ ℝ)) (Q := (Polynomial.X : Polynomial ℝ) ^ μ.size)
    (by rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hP0, hdeg, Polynomial.degree_X_pow])
  rw [Polynomial.leadingCoeff_map, Polynomial.leadingCoeff_X_pow, div_one, hlead] at h
  have h2 := h.comp tendsto_natCast_atTop_atTop
  have e : (algebraMap ℚ ℝ) (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℚ) / μ.size.factorial) =
      2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial := by
    simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (μ.part 0)] with m hm
  simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Polynomial.eval_natCast_map, hP m hm]
  simp

/-- **Proposition (prop:bounds)(b).** Staircase asymptotics. The first limit is the squeeze
  `bounds_b_first_fu` (Theorem A, the fibres of Theorem (stpoly) and bounds for `e_k`); the second
  is `thm_stpoly`. -/
theorem prop_bounds_b (μ : SP) (hμ : 0 < μ.len) :
    Tendsto (fun m : ℕ => (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty) atTop
        (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) ∧
      Tendsto (fun m : ℕ => (SP.sootCard (SP.staircase m) μ : ℝ) / (m : ℝ) ^ μ.size) atTop
        (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) :=
  ⟨bounds_b_first_fu μ hμ, bounds_b_second_fu μ hμ⟩

/-! ## 1. The image of `Φ` -/

/-- Shifted rectification of an ordinary standard tableau of strict shape `μ`: translate every
  row to start in column `ℓ - 1` (0-based) and rectify by shifted jeu de taquin. -/
def rectOrd (Q : OTab) : OTab :=
  let ℓ := Q.length
  let L : LTab := (List.range ℓ).flatMap fun i =>
    ((Q.getD i []).zipIdx).map fun e => ((i, ℓ - 1 + e.2), e.1)
  let inner := (List.range ℓ).flatMap fun i => (List.range (ℓ - 1)).filterMap fun j =>
    if i ≤ j then some (i, j) else none
  rowsOf (rectify (inner.length + 1) L inner) ℓ

/-- An ordinary standard Young tableau of shape `l`. -/
def IsSYTord (l : List ℕ) (Q : OTab) : Prop :=
  shapeOf Q = l ∧ (readingWord Q).Perm (List.range' 1 l.sum) ∧
  (∀ i t, t + 1 < (Q.getD i []).length → (Q.getD i []).getD t 0 < (Q.getD i []).getD (t + 1) 0) ∧
  (∀ i t, t < (Q.getD (i + 1) []).length → (Q.getD i []).getD t 0 < (Q.getD (i + 1) []).getD t 0)

/-! Lemma (lem:U) is proved at the end of the file (Worley–Sagan insertion). -/

/-! Proposition (prop:phiimage) is proved at the end of the file (it uses `cd_le_iff_fu`). -/

/-! ## 2. When is `|E^B| = |SOOT^can|`? -/

open Classical in
/-- `|SOOT(λ/μ)^can|`. -/
noncomputable def sootCanCard (la μ : SP) : ℕ :=
  ((SP.SOOTL la μ.parts).filter fun T => IsCanonical (ofFilling μ.parts T)).card

/-! Theorem (thm:caneq) is proved at the end of the file. -/

/-! ## 3. Shifted reverse excited diagrams -/

/-- The doubled diagram: cells `(r, s)`, `1 ≤ r ≤ n`, `|s| ≤ λ_r - 1`. -/
def doubled (la : SP) : Finset (ℕ × ℤ) :=
  (Icc 1 la.len ×ˢ Icc (-(la.part 0 : ℤ)) (la.part 0)).filter fun v =>
    v.2.natAbs + 1 ≤ la.part (v.1 - 1)

/-- `R(T) = {(n+1-|T(u)|, ±c(u))}`, minus exactly for primed entries. -/
def RT {la μ : SP} (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) :
    Finset (ℕ × ℤ) :=
  univ.image fun u => (la.len + 1 - T.absv u, if T.pr u then -(content u : ℤ) else content u)

/-- `L_c(D)`: the cells with `|s| = c`, by decreasing row. -/
noncomputable def levelList (D : Finset (ℕ × ℤ)) (c : ℕ) : List (ℕ × ℤ) :=
  ((D.filter fun v => v.2.natAbs = c).toList).mergeSort (fun a b => b.1 ≤ a.1)

/-- Admissible diagrams (conditions (i)–(iii) of §8.3), inside the doubled diagram. -/
def Admissible (la μ : SP) (D : Finset (ℕ × ℤ)) : Prop :=
  D ⊆ doubled la ∧
  (∀ c, (levelList D c).length = (μ.parts.filter fun p => decide (c < p)).length ∧
    ((levelList D c).map (·.1)).Nodup) ∧
  (∀ c i, i < (levelList D (c + 1)).length →
    let x := (levelList D c).getD i (0, 0)
    let y := (levelList D (c + 1)).getD i (0, 0)
    let x' := (levelList D c).getD (i + 1) (0, 0)
    y.1 ≤ x.1 ∧ (i + 1 < (levelList D c).length → x'.1 ≤ y.1) ∧
    (y.1 = x.1 → 0 < y.2) ∧ (i + 1 < (levelList D c).length → x'.1 = y.1 → y.2 < 0))

/-- `z(A_{(r,s)})`: the arm of `(r,s)`, bent through the diagonal if `s < 0`. -/
noncomputable def zArm (la : SP) (v : ℕ × ℤ) : ZField :=
  if 0 ≤ v.2 then zI v.2.toNat (la.part (v.1 - 1))
  else zI 0 v.2.natAbs + zI 0 (la.part (v.1 - 1))

/-! Proposition (prop:REB) is proved at the end of the file (it uses `cd_le_iff_fu`). -/

/-! ## 6. Type D -/

open Classical in
/-- `SOOT_Q`: diagonal primes allowed, same flag. -/
noncomputable def SOOTQ (la μ : SP) :
    Finset (Filling la.len μ.parts.length (fun i => μ.parts.get i)) :=
  (MSTL la.len μ.parts).filter fun T =>
    ∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u

/-! ### Type D (a): diagonal marks can be changed freely -/

section DiagMarks
variable {n : ℕ}

theorem cd_le_iff_fu {ℓ : ℕ} {sh : Fin ℓ → ℕ} (T : Filling n ℓ sh) (u v : Cell ℓ sh) :
    T.cd u ≤ T.cd v ↔ (T u).1.val < (T v).1.val ∨
      ((T u).1.val = (T v).1.val ∧ ((T u).2 = true ∨ (T v).2 = false)) := by
  simp only [Filling.cd, Filling.absv, Filling.pr]
  exact code_succ_le_iff _ _ _ _

variable (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))

theorem mst_rowK_fu (hT : IsMST T) (i : Fin μ.parts.length) :
    ∀ d t (ht : t < μ.parts.get i) (ht' : t + d < μ.parts.get i),
      (T ⟨i, ⟨t, ht⟩⟩).1.val ≤ (T ⟨i, ⟨t + d, ht'⟩⟩).1.val := by
  intro d
  induction d with
  | zero => intro t ht ht'; exact le_refl _
  | succ d ih =>
    intro t ht ht'
    have h1 := ih t ht (by omega)
    have h2 := (cd_le_iff_fu T _ _).1 (hT.row_mono i (t + d) ht')
    refine le_trans h1 ?_
    rcases h2 with h | ⟨h, -⟩
    · exact h.le
    · exact h.le

theorem mst_colK_fu (hT : IsMST T) :
    ∀ d (i i' : Fin μ.parts.length) t t' (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i'),
      i.val + d = i'.val → i.val + t = i'.val + t' →
      (T ⟨i, ⟨t, ht⟩⟩).1.val ≤ (T ⟨i', ⟨t', ht'⟩⟩).1.val := by
  intro d
  induction d with
  | zero =>
    intro i i' t t' ht ht' h1 h2
    have : i = i' := Fin.ext (by omega)
    subst this
    have : t = t' := by omega
    subst this
    exact le_refl _
  | succ d ih =>
    intro i i' t t' ht ht' h1 h2
    have hk : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
    have hg := PhiElem.part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
    rw [PhiElem.part_eq_get μ i', PhiElem.part_eq_get' μ (i.val + 1) hk] at hg
    have ht1 : t - 1 < μ.parts.get ⟨i.val + 1, hk⟩ := by omega
    have h3 := (cd_le_iff_fu T _ _).1
      (hT.col_mono i ⟨i.val + 1, hk⟩ t (t - 1) ht ht1 rfl (by show i.val + t = i.val + 1 + (t - 1); omega))
    have h4 := ih ⟨i.val + 1, hk⟩ i' (t - 1) t' ht1 ht' (by show i.val + 1 + d = _; omega)
      (by show i.val + 1 + (t - 1) = _; omega)
    omega

theorem mst_colU_fu (hT : IsMST T) :
    ∀ d (i i' : Fin μ.parts.length) t t' (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i'),
      i.val + d = i'.val → i.val + t = i'.val + t' →
      (T ⟨i, ⟨t, ht⟩⟩).1.val = (T ⟨i', ⟨t', ht'⟩⟩).1.val → (T ⟨i, ⟨t, ht⟩⟩).2 = false →
      (T ⟨i', ⟨t', ht'⟩⟩).2 = false := by
  intro d
  induction d with
  | zero =>
    intro i i' t t' ht ht' h1 h2 _ hp
    have : i = i' := Fin.ext (by omega)
    subst this
    have : t = t' := by omega
    subst this
    exact hp
  | succ d ih =>
    intro i i' t t' ht ht' h1 h2 hK hp
    have hk : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
    have hg := PhiElem.part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
    rw [PhiElem.part_eq_get μ i', PhiElem.part_eq_get' μ (i.val + 1) hk] at hg
    have ht1 : t - 1 < μ.parts.get ⟨i.val + 1, hk⟩ := by omega
    have h3 := (cd_le_iff_fu T _ _).1
      (hT.col_mono i ⟨i.val + 1, hk⟩ t (t - 1) ht ht1 rfl (by show i.val + t = i.val + 1 + (t - 1); omega))
    have h4 := mst_colK_fu μ T hT d ⟨i.val + 1, hk⟩ i' (t - 1) t' ht1 ht' (by show i.val + 1 + d = _; omega)
      (by show i.val + 1 + (t - 1) = _; omega)
    have hp1 : (T ⟨⟨i.val + 1, hk⟩, ⟨t - 1, ht1⟩⟩).2 = false := by
      rcases h3 with h3 | ⟨-, h3 | h3⟩
      · omega
      · rw [hp] at h3; exact absurd h3 (by decide)
      · exact h3
    exact ih ⟨i.val + 1, hk⟩ i' (t - 1) t' ht1 ht' (by show i.val + 1 + d = _; omega)
      (by show i.val + 1 + (t - 1) = _; omega) (by omega) hp1

/-- `IsMST` does not depend on the marks of the diagonal cells. -/
theorem mst_diag_fu (T' : Filling n μ.parts.length (fun i => μ.parts.get i)) (hT : IsMST T)
    (hk : ∀ u, (T' u).1 = (T u).1) (hp : ∀ u, u.2.val ≠ 0 → (T' u).2 = (T u).2) : IsMST T' := by
  constructor
  · intro i t h
    rw [cd_le_iff_fu, hk, hk]
    rcases (cd_le_iff_fu T _ _).1 (hT.row_mono i t h) with h0 | ⟨heq, hpq⟩
    · exact Or.inl h0
    · refine Or.inr ⟨heq, Or.inr ?_⟩
      rw [hp _ (by simp)]
      cases hq : (T ⟨i, ⟨t + 1, h⟩⟩).2 with
      | false => rfl
      | true =>
        exfalso
        rw [hq] at hpq
        have hq0 : (T ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩).2 = true := by simpa using hpq
        exact hT.primed_row i t (t + 1) (Nat.lt_of_succ_lt h) h (Nat.lt_succ_self t) hq0 hq
          (congrArg (fun x => x + 1) heq)
  · intro i i' t t' ht ht' hii hcol
    rw [cd_le_iff_fu, hk, hk]
    rcases (cd_le_iff_fu T _ _).1 (hT.col_mono i i' t t' ht ht' hii hcol) with h0 | ⟨heq, hpq⟩
    · exact Or.inl h0
    · refine Or.inr ⟨heq, Or.inl ?_⟩
      rw [hp _ (by show t ≠ 0; omega)]
      cases hq : (T ⟨i, ⟨t, ht⟩⟩).2 with
      | true => rfl
      | false =>
        exfalso
        rw [hq] at hpq
        have hq0 : (T ⟨i', ⟨t', ht'⟩⟩).2 = false := by simpa using hpq
        exact hT.unprimed_col i i' t t' ht ht' (by show i.val < i'.val; omega) hcol hq hq0
          (by simp only [Filling.absv]; omega)
  · intro i t t' ht ht' htt h1 h2 habs
    simp only [Filling.absv, Filling.pr, hk] at habs h1 h2
    rw [hp _ (by show t' ≠ 0; omega)] at h2
    have c1 := mst_rowK_fu μ T hT i (t' - 1 - t) t ht (by omega)
    have e1 : t + (t' - 1 - t) = t' - 1 := by omega
    have hrow := (cd_le_iff_fu T _ _).1 (hT.row_mono i (t' - 1) (by omega))
    have e2 : t' - 1 + 1 = t' := by omega
    simp only [e1] at c1
    simp only [e2] at hrow
    rcases hrow with h0 | ⟨heq, hpq | hpq⟩
    · omega
    · exact hT.primed_row i (t' - 1) t' (by omega) ht' (by omega) hpq h2
        (by simp only [Filling.absv]; omega)
    · rw [h2] at hpq; exact absurd hpq (by decide)
  · intro i i' t t' ht ht' hii hcol h1 h2 habs
    simp only [Filling.absv, Filling.pr, hk] at habs h1 h2
    have hlt : i.val < i'.val := hii
    rw [hp _ (by show t ≠ 0; omega)] at h1
    have h3 := mst_colU_fu μ T hT (i'.val - i.val) i i' t t' ht ht' (by omega) hcol (by omega) h1
    exact hT.unprimed_col i i' t t' ht ht' hii hcol h1 h3 (by simp only [Filling.absv]; omega)

end DiagMarks

/-- Replace the marks of the diagonal cells by `ε`. -/
def setDiag_fu {n ℓ : ℕ} {sh : Fin ℓ → ℕ} (T : Filling n ℓ sh) (ε : Fin ℓ → Bool) :
    Filling n ℓ sh :=
  fun u => ((T u).1, if u.2.val = 0 then ε u.1 else (T u).2)

/-- The marks of the diagonal cells. -/
def diagMarks_fu {n ℓ : ℕ} {sh : Fin ℓ → ℕ} (T : Filling n ℓ sh) : Fin ℓ → Bool :=
  fun i => if h : 0 < sh i then (T ⟨i, ⟨0, h⟩⟩).2 else false

theorem flag_setDiag_fu (la μ : SP) (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (ε : Fin μ.parts.length → Bool) :
    (∀ u, (setDiag_fu T ε).pr u = false →
        0 < (la.toStrictPart.lam ((setDiag_fu T ε).r u) : ℤ) - content u) ↔
      (∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u) := by
  have hdiag : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.2.val = 0 →
      0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u := by
    intro u hu
    have hk := (T u).1.isLt
    have := la.toStrictPart.pos (la.len - (T u).1.val) (by omega) (by omega)
    simp only [Filling.r, content, hu]
    push_cast
    omega
  constructor
  · intro h u hp
    by_cases hu : u.2.val = 0
    · exact hdiag u hu
    · have := h u (by simpa [setDiag_fu, Filling.pr, hu] using hp)
      simpa [setDiag_fu, Filling.r] using this
  · intro h u hp
    by_cases hu : u.2.val = 0
    · have := hdiag u hu
      simpa [setDiag_fu, Filling.r] using this
    · have := h u (by simpa [setDiag_fu, Filling.pr, hu] using hp)
      simpa [setDiag_fu, Filling.r] using this

open Classical in
theorem sumQ_fu (la μ : SP) (G : Filling la.len μ.parts.length (fun i => μ.parts.get i) → ℚ)
    (hG : ∀ T ε, G (setDiag_fu T ε) = G T) :
    ∑ T ∈ SOOTQ la μ, G T = 2 ^ μ.len * ∑ T ∈ SP.SOOTL la μ.parts, G T := by
  have hpos : ∀ i : Fin μ.parts.length, 0 < μ.parts.get i := fun i => μ.pos _ (List.get_mem _ _)
  have hmemQ : ∀ T, T ∈ SOOTQ la μ ↔ IsMST T ∧
      ∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u := by
    intro T; simp [SOOTQ, MSTL]
  have hmemP : ∀ T, T ∈ SP.SOOTL la μ.parts ↔ IsMSTP T ∧
      ∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u := by
    intro T; simp [SP.SOOTL, SOOT, MSTP]
  have e : ∑ p ∈ SP.SOOTL la μ.parts ×ˢ (univ : Finset (Fin μ.parts.length → Bool)), G p.1 =
      2 ^ μ.len * ∑ T ∈ SP.SOOTL la μ.parts, G T := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    show ∑ _y : Fin μ.parts.length → Bool, G T = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  rw [← e]
  apply Finset.sum_bij' (fun T _ => (setDiag_fu T (fun _ => false), diagMarks_fu T))
    (fun p _ => setDiag_fu p.1 p.2)
  · intro T hT
    rw [hmemQ] at hT
    rw [mem_product, hmemP]
    have hmst := mst_diag_fu μ T (setDiag_fu T (fun _ => false)) hT.1 (fun u => rfl)
      (fun u hu => by simp [setDiag_fu, hu])
    exact ⟨⟨⟨hmst.row_mono, hmst.col_mono, hmst.primed_row, hmst.unprimed_col,
      fun i h => by simp [setDiag_fu, Filling.pr]⟩, (flag_setDiag_fu la μ T _).2 hT.2⟩, mem_univ _⟩
  · intro p hp
    rw [mem_product, hmemP] at hp
    rw [hmemQ]
    exact ⟨mst_diag_fu μ p.1 (setDiag_fu p.1 p.2) hp.1.1.toIsMST (fun u => rfl)
      (fun u hu => by simp [setDiag_fu, hu]), (flag_setDiag_fu la μ p.1 p.2).2 hp.1.2⟩
  · intro T hT
    funext u
    obtain ⟨i, ⟨t, ht⟩⟩ := u
    apply Prod.ext
    · rfl
    · by_cases hu : t = 0
      · subst hu
        have h1 : diagMarks_fu T i = (T ⟨i, ⟨0, ht⟩⟩).2 := dif_pos ht
        simp [setDiag_fu, h1]
      · simp [setDiag_fu, hu]
  · intro p hp
    rw [mem_product, hmemP] at hp
    apply Prod.ext
    · funext u
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      apply Prod.ext
      · rfl
      · by_cases hu : t = 0
        · subst hu
          have := hp.1.1.diag i ht
          simp only [Filling.pr] at this
          simp [setDiag_fu, this]
        · simp [setDiag_fu, hu]
    · funext i
      show (if h : 0 < μ.parts.get i then ((setDiag_fu p.1 p.2) ⟨i, ⟨0, h⟩⟩).2 else false) = p.2 i
      rw [dif_pos (hpos i)]
      simp [setDiag_fu]
  · intro T _
    show G T = G (setDiag_fu T fun _ => false)
    exact (hG T _).symm

theorem typeD_a_fu (la μ : SP) :
    (SOOTQ la μ).card = 2 ^ μ.len * SP.sootCard la μ ∧
      ∑ T ∈ SOOTQ la μ, ∏ u, factor la.toStrictPart.lam T u =
        2 ^ μ.len * ∑ T ∈ SP.SOOTL la μ.parts, ∏ u, factor la.toStrictPart.lam T u := by
  constructor
  · have := sumQ_fu la μ (fun _ => 1) (fun _ _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    unfold SP.sootCard
    exact_mod_cast this
  · apply sumQ_fu
    intro T ε
    apply Finset.prod_congr rfl
    intro u _
    by_cases hu : u.2.val = 0
    · simp [factor, content, hu, Filling.r, setDiag_fu]
    · have e : setDiag_fu T ε u = T u := by simp [setDiag_fu, hu]
      unfold factor Filling.pr Filling.r
      rw [e]

/-! ### Type D (b), (c) -/

/-- If `ℓ(μ) = ℓ(λ)` or `λ_{ℓ+1} < μ_ℓ`, every type B array vanishes on the diagonal. -/
theorem diag_zero_fu (la μ : SP) (hμ : 0 < μ.len)
    (hc : μ.len = la.len ∨ la.part μ.len < μ.part (μ.len - 1))
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : IsBArray la μ F)
    (i : Fin μ.parts.length) (h0 : 0 < μ.parts.get i) : (F ⟨i, ⟨0, h0⟩⟩).val = 0 := by
  rcases hc with hc | hc
  · exact PhiElem.F_zero hF hc i 0 h0 (by have := i.isLt; rw [← hc]; show i.val + 0 + 1 ≤ μ.parts.length; omega)
  · have hl : μ.parts.length - 1 < μ.parts.length := by have : 0 < μ.parts.length := hμ; omega
    have hlen : μ.len = μ.parts.length := rfl
    set iL : Fin μ.parts.length := ⟨μ.parts.length - 1, hl⟩ with hiL
    have hgL : μ.part (μ.parts.length - 1) = μ.parts.get iL := PhiElem.part_eq_get μ iL
    have hpL : 0 < μ.parts.get iL := μ.pos _ (List.get_mem _ _)
    have hpL' : μ.parts.get iL - 1 < μ.parts.get iL := Nat.sub_lt hpL Nat.one_pos
    -- the last cell of the last row
    have hlast : (F ⟨iL, ⟨μ.parts.get iL - 1, hpL'⟩⟩).val = 0 := by
      by_contra hne
      have hf := (hF.fits ⟨iL, ⟨μ.parts.get iL - 1, hpL'⟩⟩).2
      have hiv : iL.val = μ.parts.length - 1 := rfl
      have ha := part_anti_fu la (i := μ.len)
        (j := iL.val + (F ⟨iL, ⟨μ.parts.get iL - 1, hpL'⟩⟩).val) (by omega)
      have hc' : la.part μ.len < μ.parts.get iL := by rw [← hgL]; exact hc
      have hf' : μ.parts.get iL - 1 <
          la.part (iL.val + (F ⟨iL, ⟨μ.parts.get iL - 1, hpL'⟩⟩).val) := hf
      omega
    have h1 := PhiElem.row_chain hF iL (μ.parts.get iL - 1) 0 hpL (by rw [Nat.zero_add]; exact hpL')
    simp only [Nat.zero_add] at h1
    rw [hlast] at h1
    -- move up the column of `(ℓ, ℓ)` to row `i`, then left along row `i`
    have hgap := PhiElem.part_gap μ (k := i.val) (i := μ.parts.length - 1) (by have := i.isLt; omega) hl
    rw [PhiElem.part_eq_get μ i, hgL] at hgap
    have ht : μ.parts.length - 1 - i.val < μ.parts.get i := by omega
    have h2 := PhiElem.col_chain hF (μ.parts.length - 1 - i.val) i iL (μ.parts.length - 1 - i.val) 0
      ht hpL (by have := i.isLt; show i.val + _ = μ.parts.length - 1; omega)
      (by have := i.isLt; show i.val + _ = μ.parts.length - 1 + 0; omega)
    have h3 := PhiElem.row_chain hF i (μ.parts.length - 1 - i.val) 0 h0 (by omega)
    simp only [Nat.zero_add] at h3
    omega

/-- Otherwise the array `1` on the last row and `0` elsewhere is a type B array. -/
theorem diag_one_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (hp : μ.part (μ.len - 1) ≤ la.part μ.len) :
    ∃ F ∈ EB la μ, ¬ ∀ u : Cell μ.parts.length (fun i => μ.parts.get i),
      u.2.val = 0 → Even (F u).val := by
  classical
  have hlen : μ.len = μ.parts.length := rfl
  have h1 : 1 < la.len := by omega
  let F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len :=
    fun u => if u.1.val = μ.parts.length - 1 then ⟨1, h1⟩ else ⟨0, by omega⟩
  have hF : IsBArray la μ F := by
    refine ⟨fun i t ht => le_refl _, fun i i' t t' ht ht' hii _ => ?_, fun u => ?_⟩
    · have hi' := i'.isLt
      show (if i.val = μ.parts.length - 1 then (⟨1, h1⟩ : Fin la.len) else ⟨0, by omega⟩) ≤ _
      rw [if_neg (by omega)]
      exact Nat.zero_le _
    · obtain ⟨i, t⟩ := u
      have hi := i.isLt
      have ht : t.val < μ.parts.get i := t.isLt
      have hg := PhiElem.part_eq_get μ i
      show i.val + (if i.val = μ.parts.length - 1 then (⟨1, h1⟩ : Fin la.len) else ⟨0, by omega⟩).val
          < la.len ∧ t.val < la.part (i.val + (if i.val = μ.parts.length - 1 then
            (⟨1, h1⟩ : Fin la.len) else ⟨0, by omega⟩).val)
      by_cases hi1 : i.val = μ.parts.length - 1
      · rw [if_pos hi1]
        simp only
        rw [show i.val + 1 = μ.len by omega]
        have hp' : μ.part i.val ≤ la.part μ.len := by rw [hi1]; exact hp
        exact ⟨hlt, by omega⟩
      · rw [if_neg hi1]
        simp only [Nat.add_zero]
        have := h.2 i.val
        exact ⟨by omega, by omega⟩
  refine ⟨F, by simp [EB, hF], fun hall => ?_⟩
  have hl : μ.parts.length - 1 < μ.parts.length := by omega
  have hpos : 0 < μ.parts.get ⟨μ.parts.length - 1, hl⟩ := μ.pos _ (List.get_mem _ _)
  have := hall ⟨⟨μ.parts.length - 1, hl⟩, ⟨0, hpos⟩⟩ rfl
  have hv : (F ⟨⟨μ.parts.length - 1, hl⟩, ⟨0, hpos⟩⟩).val = 1 := by simp [F]
  rw [hv] at this
  exact absurd this (by decide)

theorem typeD_b_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (ED la μ).card = (EB la μ).card ↔
      μ.len = la.len ∨ la.part μ.len < μ.part (μ.len - 1) := by
  classical
  constructor
  · intro heq
    by_contra hc
    rw [not_or, not_lt] at hc
    obtain ⟨F, hF, hodd⟩ := diag_one_fu la μ h hμ (lt_of_le_of_ne h.1 hc.1) hc.2
    have : (ED la μ).card < (EB la μ).card := by
      apply Finset.card_lt_card
      unfold ED
      exact Finset.filter_ssubset.2 ⟨F, hF, hodd⟩
    omega
  · intro hc
    unfold ED
    rw [Finset.filter_true_of_mem]
    intro F hF u hu
    have hF' : IsBArray la μ F := by simpa [EB] using hF
    obtain ⟨i, ⟨t, ht⟩⟩ := u
    simp only at hu
    subst hu
    rw [diag_zero_fu la μ hμ hc F hF' i ht]
    exact Even.zero

theorem typeD_c_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (ED la μ).card = SP.sootCard la μ ↔
      μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i := by
  have hEB := thm_EBSOOT la μ h
  have hEq := (thm_equality la μ h hμ).2.1
  constructor
  · intro hED
    have h1 : (EB la μ).card = SP.sootCard la μ := by omega
    have h2 : (ED la μ).card = (EB la μ).card := by omega
    rcases hEq.1 h1 with hp | hp
    · have hl : μ.len = 1 := by simp [SP.len, hp]
      have hp0 : μ.part 0 = 1 := by simp [SP.part, hp]
      have hla : la.len = 1 := by
        rcases (typeD_b_fu la μ h hμ).1 h2 with hb | hb
        · omega
        · rw [hl] at hb
          simp only [Nat.sub_self, hp0] at hb
          by_contra hne
          have := PhiElem.part_pos la (i := 1) (by have := h.1; show 1 < la.len; omega)
          omega
      exact ⟨by omega, fun i hi1 hi2 => by omega⟩
    · exact hp
  · intro hc
    rw [(typeD_b_fu la μ h hμ).2 (Or.inl hc.1)]
    exact hEq.2 (Or.inr hc)

/-- **Proposition (prop:typeD).** (a) and (b) are proved outright; (c) uses `thm_EBSOOT` and
  `thm_equality`. -/
theorem prop_typeD (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    ((SOOTQ la μ).card = 2 ^ μ.len * SP.sootCard la μ ∧
      ∑ T ∈ SOOTQ la μ, ∏ u, factor la.toStrictPart.lam T u =
        2 ^ μ.len * ∑ T ∈ SP.SOOTL la μ.parts, ∏ u, factor la.toStrictPart.lam T u) ∧
    ((ED la μ).card = (EB la μ).card ↔
      μ.len = la.len ∨ la.part μ.len < μ.part (μ.len - 1)) ∧
    ((ED la μ).card = SP.sootCard la μ ↔
      μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) :=
  ⟨typeD_a_fu la μ, typeD_b_fu la μ h hμ, typeD_c_fu la μ h hμ⟩

/-! ## Proposition (prop:phiimage) -/

/-! ### Cited facts on Schensted insertion, evacuation and mixed insertion

These are literature results used by the note in the proof of Proposition (prop:phiimage). They
are stated for the concrete algorithms of `Insertion.lean` and were checked with `#eval` on all
words over `[3]` of length `≤ 6` (and `[4]`, length `≤ 5`), resp. all permutations of length `≤ 6`. -/

/-- A semistandard Young tableau (left-justified rows) with entries in `[n]`. -/
def IsSSYT_fu (n : ℕ) (Y : OTab) : Prop :=
  (∀ row ∈ Y, row ≠ []) ∧ (∀ i, (Y.getD (i + 1) []).length ≤ (Y.getD i []).length) ∧
  (∀ row ∈ Y, ∀ x ∈ row, 1 ≤ x ∧ x ≤ n) ∧
  (∀ i t, t + 1 < (Y.getD i []).length → (Y.getD i []).getD t 0 ≤ (Y.getD i []).getD (t + 1) 0) ∧
  (∀ i t, t < (Y.getD (i + 1) []).length → (Y.getD i []).getD t 0 < (Y.getD (i + 1) []).getD t 0)

/-- Alias of `schutzenberger_evacA_involution_cited` (Phi.lean); `IsSSYT_fu` and `IsSSYT_ev` are
  the same definition. Not a cited lemma of its own: it has no `sorry`. The cited fact (Schützenberger; see Sagan, *The Symmetric Group*, Ch. 3, as used in Remark
  (rem:gap) of the note; Fulton, *Young Tableaux*, App. A.1). For a semistandard `Y` with entries
  in `[n]`: `P_RSK(w(Y)) = Y`, `P_RSK(w̄) = evac(P_RSK(w))`, evacuation is a shape-preserving
  involution. With `evacA n Y = P_RSK(w̄(Y))` this reads as follows. -/
theorem schutzenberger_evacA_invol_fu (n : ℕ) (Y : OTab) (hY : IsSSYT_fu n Y) :
    evacA n (evacA n Y) = Y ∧ shapeOf (evacA n Y) = shapeOf Y :=
  schutzenberger_evacA_involution_cited n Y hY

/-- Alias of `schensted_Prsk_semistandard_cited` (Phi.lean); not a cited lemma of its own.
  The cited fact (Schensted 1961; Sagan,
  *The Symmetric Group*, Thm 3.1.1 and §3.4): the insertion
  tableau of a word over `[n]` is semistandard with entries in `[n]`. -/
theorem schensted_Prsk_ssyt_fu (n : ℕ) (u : List ℕ) (hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) :
    IsSSYT_fu n (Prsk u) :=
  schensted_Prsk_semistandard_cited n u hu

/-- **Cited** (Schensted 1961; Knuth 1970): the recording tableau is standard of the shape of the
  insertion tableau. -/
theorem schensted_Qrsk_syt_cited (u : List ℕ) : IsSYTord (shapeOf (Prsk u)) (Qrsk u) := by
  sorry

/-- **Cited** (Robinson–Schensted–Knuth correspondence for words; Knuth 1970, Sagan Thm 3.1.1):
  a word is determined by its insertion and recording tableaux. -/
theorem knuth_rsk_inj_cited (u w : List ℕ) (hP : Prsk u = Prsk w) (hQ : Qrsk u = Qrsk w) :
    u = w := by
  sorry

/-- **Cited** (Schensted 1961): the recording tableau is unchanged by standardization. -/
theorem schensted_Qrsk_standardize_cited (u : List ℕ) : Qrsk (standardize u) = Qrsk u := by
  sorry

/-- **Cited** (Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50 (1989),
  Thm 6.10 with Cor. 6.3, Rem. 5.6, Cor. 5.5; this is Step 2 of Lemma (lem:Q) in the note): for a
  permutation `v`, `Q_mix(v)` is the shifted rectification of `Q_RSK(v)`. `rectOrd` keeps one
  (possibly empty) row for each row of its argument, hence the filter. -/
theorem haiman_Qmix_rect_cited (v : List ℕ) (hv : v.Perm (List.range' 1 v.length)) :
    (rectOrd (Qrsk v)).filter (· ≠ []) = Qmix v := by
  sorry

/-! ### List tableaux: elementary facts -/

theorem len_getD_fu {α : Type*} (X : List (List α)) (l : List ℕ) (h : shapeOf X = l) (a : ℕ) :
    (X.getD a []).length = l.getD a 0 := by
  subst h
  simp only [shapeOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[a]? <;> simp

theorem isUnprimedTab_arrayRows_fu (la μ : SP)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : IsBArray la μ F) :
    IsUnprimedTab la.len μ.parts (arrayRows F) := by
  have hrowlen : ∀ i (hi : i < μ.parts.length),
      ((arrayRows F).getD i []).length = μ.parts.get ⟨i, hi⟩ := by
    intro i hi; rw [PhiElem.arrayRows_row F i hi, List.length_ofFn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shapeOf, arrayRows, List.map_ofFn, Function.comp_def]
  · intro row hrow x hx
    simp only [arrayRows, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    simp only [List.mem_ofFn] at hx
    obtain ⟨t, rfl⟩ := hx
    have := (hF.fits ⟨i, t⟩).1
    simp only at this
    omega
  · intro i t ht
    by_cases hi : i < μ.parts.length
    · rw [hrowlen i hi] at ht
      rw [PhiElem.arrayRows_getD F i t hi (Nat.lt_of_succ_lt ht),
        PhiElem.arrayRows_getD F i (t + 1) hi ht]
      have := hF.row_mono ⟨i, hi⟩ t ht
      have h2 : (F ⟨⟨i, hi⟩, ⟨t, Nat.lt_of_succ_lt ht⟩⟩).val ≤ (F ⟨⟨i, hi⟩, ⟨t + 1, ht⟩⟩).val := this
      omega
    · rw [PhiElem.arrayRows_row_none F i (by omega)] at ht
      simp at ht
  · intro i t ht ht'
    by_cases hi : i + 1 < μ.parts.length
    · have hi0 : i < μ.parts.length := by omega
      rw [hrowlen i hi0] at ht
      rw [hrowlen (i + 1) hi] at ht'
      rw [PhiElem.arrayRows_getD F i (t + 1) hi0 ht, PhiElem.arrayRows_getD F (i + 1) t hi ht']
      have := hF.col_mono ⟨i, hi0⟩ ⟨i + 1, hi⟩ (t + 1) t ht ht' rfl (by show i + (t + 1) = i + 1 + t; omega)
      have h2 : (F ⟨⟨i, hi0⟩, ⟨t + 1, ht⟩⟩).val ≤ (F ⟨⟨i + 1, hi⟩, ⟨t, ht'⟩⟩).val := this
      omega
    · rw [PhiElem.arrayRows_row_none F (i + 1) (by omega)] at ht'
      simp at ht'

theorem rowlen_unprimedTab_fu (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (a : ℕ) : (X.getD a []).length = μ.part a := len_getD_fu X μ.parts hX.1 a

theorem validShifted_of_unprimedTab_fu (n : ℕ) (μ : SP) (X : OTab)
    (hX : IsUnprimedTab n μ.parts X) : ValidShifted X := by
  intro a t ht
  refine hX.2.2.2 a t ?_ ht
  rw [rowlen_unprimedTab_fu n μ X hX (a + 1)] at ht
  rw [rowlen_unprimedTab_fu n μ X hX a]
  have hlt : a + 1 < μ.len := PhiElem.lt_len_of_lt_part μ ht
  have := SP.part_lt μ (Nat.lt_add_one a) hlt
  omega

theorem ssyt_of_unprimedTab_fu (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    IsSSYT_fu n X := by
  have hlen := rowlen_unprimedTab_fu n μ X hX
  refine ⟨?_, ?_, hX.2.1, hX.2.2.1, ?_⟩
  · intro row hrow hne
    have : row.length ∈ shapeOf X := List.mem_map.2 ⟨row, hrow, rfl⟩
    rw [hX.1] at this
    have := μ.pos _ this
    rw [hne] at this
    simp at this
  · intro i
    rw [hlen (i + 1), hlen i]
    exact part_anti_fu μ (Nat.le_succ i)
  · intro i t ht
    have ht0 := ht
    rw [hlen (i + 1)] at ht0
    have hl0 := hlen i
    have hlt : i + 1 < μ.len := PhiElem.lt_len_of_lt_part μ ht0
    have hp := SP.part_lt μ (Nat.lt_add_one i) hlt
    have h1 := hX.2.2.1 i t (by omega)
    have h2 := hX.2.2.2 i t (by omega) ht
    omega

theorem unprimed_eq_fu (T : STab) (hT : Unprimed T) : unprimedSTab (absRows T) = T := by
  simp only [unprimedSTab, absRows, List.map_map]
  conv_rhs => rw [← List.map_id T]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_apply, List.map_map, id]
  conv_rhs => rw [← List.map_id row]
  apply List.map_congr_left
  intro e he
  have := hT row hrow e he
  simp only [Function.comp_apply, id]
  rw [← this]

theorem map_getD_fu (row : List ML) (t : ℕ) (ht : t < row.length) :
    (row.map (·.1)).getD t 0 = (row.getD t (1, false)).1 := by
  simp [List.getD_eq_getElem?_getD, ht]

/-- An unprimed tableau of `SOOT(λ/μ)`, read as rows of integers, is an unprimed shifted tableau. -/
theorem isUnprimedTab_absRows_fu (la μ : SP) (T : STab) (hT : InSOOT la μ.parts T)
    (hU : Unprimed T) : IsUnprimedTab la.len μ.parts (absRows T) := by
  obtain ⟨hsh, hent, hfill⟩ := hT
  have hshape : shapeOf (absRows T) = μ.parts := by
    rw [← hsh]; simp [shapeOf, absRows, Function.comp_def]
  have hrowT : ∀ i, (absRows T).getD i [] = (T.getD i []).map (·.1) := by
    intro i
    simp only [absRows, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T[i]? <;> simp
  have hlenT : ∀ i, (T.getD i []).length = μ.parts.getD i 0 := len_getD_fu T μ.parts hsh
  -- an entry of `T`, as an entry of the filling
  have key : ∀ i t (ht : t < (T.getD i []).length),
      ∃ (hn : 0 < la.len) (hi : i < μ.parts.length) (ht' : t < μ.parts.get ⟨i, hi⟩),
        ((absRows T).getD i []).getD t 0 = (toFilling la.len hn μ.parts T ⟨⟨i, hi⟩, ⟨t, ht'⟩⟩).1.val + 1 ∧
        (toFilling la.len hn μ.parts T ⟨⟨i, hi⟩, ⟨t, ht'⟩⟩).2 = false := by
    intro i t ht
    have hi : i < μ.parts.length := by
      by_contra hc
      rw [hlenT, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht
      simp at ht
    have hiT : i < T.length := by
      have : T.length = μ.parts.length := by rw [← hsh]; simp [shapeOf]
      omega
    have hrow : T.getD i [] ∈ T := PhiElem.getD_mem T [] i hiT
    have hmem : (T.getD i []).getD t (1, false) ∈ T.getD i [] := PhiElem.getD_mem _ _ t ht
    have hb := hent _ hrow _ hmem
    have hn : 0 < la.len := by omega
    have ht' : t < μ.parts.get ⟨i, hi⟩ := by
      rw [← getD_eq_get', ← hlenT]; exact ht
    refine ⟨hn, hi, ht', ?_, ?_⟩
    · rw [hrowT]
      have hv : (toFilling la.len hn μ.parts T ⟨⟨i, hi⟩, ⟨t, ht'⟩⟩).1.val =
          (((T.getD i []).getD t (1, false)).1 - 1) % la.len := rfl
      rw [hv, Nat.mod_eq_of_lt (by omega), map_getD_fu _ t ht]
      omega
    · show ((T.getD i []).getD t (1, false)).2 = false
      exact hU _ hrow _ hmem
  refine ⟨hshape, ?_, ?_, ?_⟩
  · intro row hrow x hx
    simp only [absRows, List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact hent r hr e he
  · intro i t ht
    rw [hrowT, List.length_map] at ht
    obtain ⟨hn, hi, ht1, e1, p1⟩ := key i t (by omega)
    obtain ⟨_, _, ht2, e2, p2⟩ := key i (t + 1) ht
    have hM : IsMSTP (toFilling la.len hn μ.parts T) := by
      have := Finset.mem_of_mem_filter _ (hfill hn)
      simpa [MSTP] using this
    have := (cd_le_iff_fu _ _ _).1 (hM.row_mono ⟨i, hi⟩ t ht2)
    rw [e1, e2]
    omega
  · intro i t ht ht'
    rw [hrowT, List.length_map] at ht ht'
    obtain ⟨hn, hi, ht1, e1, p1⟩ := key i (t + 1) ht
    obtain ⟨_, hi', ht2, e2, p2⟩ := key (i + 1) t ht'
    have hM : IsMSTP (toFilling la.len hn μ.parts T) := by
      have := Finset.mem_of_mem_filter _ (hfill hn)
      simpa [MSTP] using this
    have hle := (cd_le_iff_fu _ _ _).1
      (hM.col_mono ⟨i, hi⟩ ⟨i + 1, hi'⟩ (t + 1) t ht1 ht2 rfl (by show i + (t + 1) = i + 1 + t; omega))
    have hne := hM.unprimed_col ⟨i, hi⟩ ⟨i + 1, hi'⟩ (t + 1) t ht1 ht2 (by show i < i + 1; omega)
      (by show i + (t + 1) = i + 1 + t; omega) p1 p2
    simp only [Filling.absv] at hne
    rw [e1, e2]
    omega

theorem revComp_mem_fu (n : ℕ) (X : OTab) (hX : ∀ row ∈ X, ∀ x ∈ row, 1 ≤ x ∧ x ≤ n) :
    ∀ x ∈ revComp n (readingWord X), 1 ≤ x ∧ x ≤ n := by
  intro x hx
  simp only [revComp, readingWord, List.mem_reverse, List.mem_map, List.mem_flatten] at hx
  obtain ⟨y, ⟨row, hrow, hy⟩, rfl⟩ := hx
  have := hX row hrow y hy
  omega

theorem Qmix_revComp_fu (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    Qmix (revComp n (readingWord X)) = superstandard μ.parts := by
  have hC := lem_inC1 n μ X hX
  set u := revComp n (readingWord X)
  have hlen : (standardize u).length = μ.size := hC.1
  have hperm : (standardize u).Perm (List.range' 1 μ.size) := by
    have := standardize_perm_eb u
    rw [← standardize_length_eb u, hlen] at this; exact this
  have hQ := lem_Q μ (standardize u) hperm hC
  have hst : standardize (standardize u) = standardize u :=
    standardize_of_perm_eb _ (by rw [hlen]; exact hperm)
  have : Qmix u = Qmix (standardize u) := by unfold Qmix; rw [hst]
  rw [this, hQ]

theorem rectOrd_length_fu (Q : OTab) : (rectOrd Q).length = Q.length := by
  simp [rectOrd, rowsOf]

/-! ### Proposition (prop:REB) -/

theorem filter_len_iff_fu (l : List ℕ) (hl : l.Pairwise (· > ·)) (c i : ℕ) :
    i < (l.filter fun p => decide (c < p)).length ↔ ∃ h : i < l.length, c < l[i] := by
  induction l generalizing i with
  | nil => simp
  | cons p rest ih =>
    rw [List.pairwise_cons] at hl
    by_cases hp : c < p
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      cases i with
      | zero => simp [hp]
      | succ i =>
        constructor
        · intro h
          obtain ⟨h1, h2⟩ := (ih hl.2 i).1 (by simpa using h)
          exact ⟨by simpa using h1, by simpa using h2⟩
        · rintro ⟨h1, h2⟩
          have := (ih hl.2 i).2 ⟨by simpa using h1, by simpa using h2⟩
          simpa using this
    · have hrest : rest.filter (fun p => decide (c < p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have := hl.1 q hq
        simp only [decide_eq_true_eq]; omega
      rw [List.filter_cons_of_neg (by simpa using hp), hrest]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      rintro ⟨h, hc⟩
      cases i with
      | zero => simp at hc; omega
      | succ i =>
        simp only [List.getElem_cons_succ] at hc
        have := hl.1 _ (List.getElem_mem (by simpa using h))
        omega

theorem dlen_lt_fu (μ : SP) {c i : ℕ}
    (h : i < (μ.parts.filter fun p => decide (c < p)).length) : i < μ.parts.length :=
  ((filter_len_iff_fu μ.parts μ.strict c i).1 h).1

theorem dlen_gt_fu (μ : SP) {c i : ℕ}
    (h : i < (μ.parts.filter fun p => decide (c < p)).length) :
    c < μ.parts.get ⟨i, dlen_lt_fu μ h⟩ := by
  obtain ⟨h1, h2⟩ := (filter_len_iff_fu μ.parts μ.strict c i).1 h
  exact h2

theorem dlen_of_cell_fu (μ : SP) {c : ℕ} (i : Fin μ.parts.length) (h : c < μ.parts.get i) :
    i.val < (μ.parts.filter fun p => decide (c < p)).length :=
  (filter_len_iff_fu μ.parts μ.strict c i.val).2 ⟨i.isLt, h⟩

/-- `L_c(D)` is the only strictly row-decreasing list of the level-`c` cells. -/
theorem levelList_eq_fu (D : Finset (ℕ × ℤ)) (c : ℕ) (l : List (ℕ × ℤ))
    (hmem : ∀ v, v ∈ l ↔ v ∈ D ∧ v.2.natAbs = c) (hsorted : l.Pairwise (fun a b => b.1 < a.1)) :
    levelList D c = l := by
  unfold levelList
  have hnd : l.Nodup := hsorted.imp (fun {a b} h heq => by rw [heq] at h; exact lt_irrefl _ h)
  have hperm : ((D.filter fun v => v.2.natAbs = c).toList.mergeSort
      (fun a b => decide (b.1 ≤ a.1))).Perm l := by
    refine (List.mergeSort_perm _ _).trans ?_
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) hnd
    ext v
    simp [hmem]
  have hrow : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
    intro a ha b hb hab
    have hmapnd : (l.map (·.1)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hsorted.imp (fun {a b} h => ne_of_gt h)
    exact List.inj_on_of_nodup_map hmapnd ha hb hab
  apply List.Perm.eq_of_pairwise (le := fun a b => decide (b.1 ≤ a.1) = true) _ _ _ hperm
  · intro a b ha hb h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    exact hrow a (hperm.mem_iff.1 ha) b hb (le_antisymm h2 h1)
  · apply List.pairwise_mergeSort
    · intro a b c' h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢
      exact h2.trans h1
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  · exact hsorted.imp (fun {a b} h => by simp only [decide_eq_true_eq]; exact h.le)

section REB
variable {la μ : SP}

/-- The cell of `R(T)` coming from `u`. -/
def ptR_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : ℕ × ℤ :=
  (la.len + 1 - T.absv u, if T.pr u then -(content u : ℤ) else content u)

theorem ptR_abs_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : (ptR_fu T u).2.natAbs = content u := by
  unfold ptR_fu
  split_ifs <;> simp

/-- The level-`c` cells of `R(T)`, by increasing row of `μ`. -/
def lvlT_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (c : ℕ) : List (ℕ × ℤ) :=
  List.ofFn fun i : Fin (μ.parts.filter fun p => decide (c < p)).length =>
    ptR_fu T ⟨⟨i.val, dlen_lt_fu μ i.isLt⟩, ⟨c, dlen_gt_fu μ i.isLt⟩⟩

theorem lvlT_getD_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (c i : ℕ)
    (h : i < (μ.parts.filter fun p => decide (c < p)).length) :
    (lvlT_fu T c).getD i (0, 0) = ptR_fu T ⟨⟨i, dlen_lt_fu μ h⟩, ⟨c, dlen_gt_fu μ h⟩⟩ := by
  unfold lvlT_fu
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem absv_le_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : T.absv u ≤ la.len := by
  have := (T u).1.isLt
  simp only [Filling.absv]; omega

theorem lvlT_sorted_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) (c : ℕ) : (lvlT_fu T c).Pairwise (fun a b => b.1 < a.1) := by
  unfold lvlT_fu
  rw [List.pairwise_ofFn]
  intro i j hij
  have h1 := PhiElem.diag_chain μ T hT (j.val - i.val) ⟨i.val, dlen_lt_fu μ i.isLt⟩
    ⟨j.val, dlen_lt_fu μ j.isLt⟩ c (dlen_gt_fu μ i.isLt) (dlen_gt_fu μ j.isLt)
    (by have : i.val < j.val := hij; show i.val + (j.val - i.val) = j.val; omega)
  have h2 := absv_le_fu T ⟨⟨j.val, dlen_lt_fu μ j.isLt⟩, ⟨c, dlen_gt_fu μ j.isLt⟩⟩
  have hij' : i.val < j.val := hij
  show la.len + 1 - T.absv _ < la.len + 1 - T.absv _
  omega

theorem levelList_RT_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) (c : ℕ) : levelList (RT T) c = lvlT_fu T c := by
  apply levelList_eq_fu _ _ _ _ (lvlT_sorted_fu T hT c)
  intro v
  constructor
  · intro hv
    simp only [lvlT_fu, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ptR_abs_fu T _⟩
  · rintro ⟨hv, hc⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    have hc' : content u = c := by rw [← ptR_abs_fu T u]; exact hc
    obtain ⟨i, ⟨t, ht⟩⟩ := u
    simp only [content] at hc'
    subst hc'
    simp only [lvlT_fu, List.mem_ofFn]
    exact ⟨⟨i.val, dlen_of_cell_fu μ i ht⟩, rfl⟩

theorem RT_admissible_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL la μ.parts) : Admissible la μ (RT T) := by
  classical
  have hM : IsMSTP T := by
    have := Finset.mem_of_mem_filter _ hT
    simpa [MSTP] using this
  have hflag := soot_all_cells la μ.parts T hT
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    have hk := (T u).1.isLt
    have hf := hflag u
    have habs : (if T.pr u then -(content u : ℤ) else (content u : ℤ)).natAbs = content u :=
      ptR_abs_fu T u
    have hlam : la.toStrictPart.lam (T.r u) = la.part (la.len + 1 - T.absv u - 1) := by
      simp only [SP.toStrictPart, Filling.r, Filling.absv]
      congr 1; omega
    have hp0 : la.toStrictPart.lam (T.r u) ≤ la.part 0 := by
      rw [hlam]; exact part_anti_fu la (Nat.zero_le _)
    simp only [doubled, mem_filter, mem_product, mem_Icc, Filling.absv]
    refine ⟨⟨⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [habs]
      simp only [Filling.absv] at hlam
      rw [← hlam]; omega
  · intro c
    rw [levelList_RT_fu T hM c]
    refine ⟨by simp [lvlT_fu], ?_⟩
    rw [List.Nodup, List.pairwise_map]
    exact (lvlT_sorted_fu T hM c).imp (fun {a b} h => (ne_of_gt h))
  · intro c i hi
    rw [levelList_RT_fu T hM (c + 1)] at hi
    have hi1 : i < (μ.parts.filter fun p => decide (c + 1 < p)).length := by
      simpa [lvlT_fu] using hi
    have hi0 : i < (μ.parts.filter fun p => decide (c < p)).length := by
      have h1 := dlen_gt_fu μ hi1
      exact dlen_of_cell_fu μ ⟨i, dlen_lt_fu μ hi1⟩ (by omega)
    have hlen0 : (lvlT_fu T c).length = (μ.parts.filter fun p => decide (c < p)).length := by
      simp [lvlT_fu]
    dsimp only
    rw [levelList_RT_fu T hM (c + 1), levelList_RT_fu T hM c, lvlT_getD_fu T (c + 1) i hi1,
      lvlT_getD_fu T c i hi0]
    have hlt := dlen_lt_fu μ hi1
    have hg1 := dlen_gt_fu μ hi1
    have hg0 := dlen_gt_fu μ hi0
    have hrow := absv_le_of_cd_le T _ _ (hM.row_mono ⟨i, hlt⟩ c hg1)
    have hb1 := absv_le_fu T ⟨⟨i, hlt⟩, ⟨c + 1, hg1⟩⟩
    have hb0 := absv_le_fu T ⟨⟨i, hlt⟩, ⟨c, hg0⟩⟩
    have hda := lem_diag_a μ T hM
    refine ⟨?_, ?_, ?_, ?_⟩
    · show la.len + 1 - T.absv _ ≤ la.len + 1 - T.absv _
      omega
    · intro hi2
      rw [hlen0] at hi2
      rw [lvlT_getD_fu T c (i + 1) hi2]
      have hcol := absv_le_of_cd_le T _ _ (hM.col_mono ⟨i, hlt⟩ ⟨i + 1, dlen_lt_fu μ hi2⟩ (c + 1) c hg1
        (dlen_gt_fu μ hi2) rfl (by show i + (c + 1) = i + 1 + c; omega))
      show la.len + 1 - T.absv _ ≤ la.len + 1 - T.absv _
      omega
    · intro heq
      have heq' : la.len + 1 - T.absv ⟨⟨i, hlt⟩, ⟨c + 1, hg1⟩⟩ =
          la.len + 1 - T.absv ⟨⟨i, hlt⟩, ⟨c, hg0⟩⟩ := heq
      have hp := hda.1 ⟨i, hlt⟩ c hg1 (by omega)
      show 0 < (if T.pr _ then -((content _ : ℕ) : ℤ) else _)
      rw [hp]
      simp [content] <;> omega
    · intro hi2 heq
      rw [hlen0] at hi2
      rw [lvlT_getD_fu T c (i + 1) hi2] at heq
      have heq' : la.len + 1 - T.absv ⟨⟨i + 1, dlen_lt_fu μ hi2⟩, ⟨c, dlen_gt_fu μ hi2⟩⟩ =
          la.len + 1 - T.absv ⟨⟨i, hlt⟩, ⟨c + 1, hg1⟩⟩ := heq
      have hb2 := absv_le_fu T ⟨⟨i + 1, dlen_lt_fu μ hi2⟩, ⟨c, dlen_gt_fu μ hi2⟩⟩
      have hp := hda.2 ⟨i, hlt⟩ ⟨i + 1, dlen_lt_fu μ hi2⟩ rfl c hg1 (dlen_gt_fu μ hi2) (by omega)
      show (if T.pr _ then -((content _ : ℕ) : ℤ) else _) < 0
      rw [hp]
      simp [content] <;> omega

end REB

section REB2
variable {la μ : SP}

theorem RT_inj_fu (T T' : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL la μ.parts) (hT' : T' ∈ SP.SOOTL la μ.parts) (h : RT T = RT T') :
    T = T' := by
  classical
  have hM : IsMSTP T := ((mem_sootl_fu la μ.parts T).1 hT).1
  have hM' : IsMSTP T' := ((mem_sootl_fu la μ.parts T').1 hT').1
  funext u
  obtain ⟨i, ⟨c, hc⟩⟩ := u
  have e : ptR_fu T ⟨i, ⟨c, hc⟩⟩ = ptR_fu T' ⟨i, ⟨c, hc⟩⟩ := by
    have h1 := lvlT_getD_fu T c i.val (dlen_of_cell_fu μ i hc)
    have h2 := lvlT_getD_fu T' c i.val (dlen_of_cell_fu μ i hc)
    rw [← levelList_RT_fu T hM c] at h1
    rw [← levelList_RT_fu T' hM' c, ← h] at h2
    exact h1.symm.trans h2
  simp only [ptR_fu, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have b1 := (T ⟨i, ⟨c, hc⟩⟩).1.isLt
  have b2 := (T' ⟨i, ⟨c, hc⟩⟩).1.isLt
  apply Prod.ext
  · apply Fin.ext
    simp only [Filling.absv] at e1
    omega
  · by_cases hc0 : c = 0
    · subst hc0
      have d1 := hM.diag i hc
      have d2 := hM'.diag i hc
      simp only [Filling.pr] at d1 d2
      rw [d1, d2]
    · simp only [Filling.pr, content] at e2
      cases hp : (T ⟨i, ⟨c, hc⟩⟩).2 <;> cases hp' : (T' ⟨i, ⟨c, hc⟩⟩).2 <;>
        simp only [hp, hp'] at e2 ⊢ <;> simp at e2 <;> omega

theorem ptR_inj_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hM : IsMSTP T) :
    Function.Injective (ptR_fu T) := by
  rintro ⟨i, ⟨c, hc⟩⟩ ⟨j, ⟨c', hc'⟩⟩ h
  have h1 := ptR_abs_fu T ⟨i, ⟨c, hc⟩⟩
  have h2 := ptR_abs_fu T ⟨j, ⟨c', hc'⟩⟩
  rw [h] at h1
  have hcc : c = c' := by simp only [content] at h1 h2; omega
  subst hcc
  have hfst : la.len + 1 - T.absv ⟨i, ⟨c, hc⟩⟩ = la.len + 1 - T.absv ⟨j, ⟨c, hc'⟩⟩ :=
    congrArg Prod.fst h
  have b1 := absv_le_fu T ⟨i, ⟨c, hc⟩⟩
  have b2 := absv_le_fu T ⟨j, ⟨c, hc'⟩⟩
  have hij : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have := PhiElem.diag_chain μ T hM (j.val - i.val) i j c hc hc' (by omega)
      omega
    · exact heq
    · have := PhiElem.diag_chain μ T hM (i.val - j.val) j i c hc' hc (by omega)
      omega
  subst hij
  rfl

/-- A filling with the local row rule (`k < k'`, or equal with the right entry unprimed), the
  local column rule (`k < k'`, or equal with the upper entry primed) and an unprimed diagonal is
  a marked shifted tableau. -/
theorem local_mstp_fu {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hR : ∀ (i : Fin μ.parts.length) (t : ℕ) (h : t + 1 < μ.parts.get i),
      (T ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩).1.val < (T ⟨i, ⟨t + 1, h⟩⟩).1.val ∨
        ((T ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩).1.val = (T ⟨i, ⟨t + 1, h⟩⟩).1.val ∧
          (T ⟨i, ⟨t + 1, h⟩⟩).2 = false))
    (hC : ∀ (i i' : Fin μ.parts.length) (t : ℕ) (ht : t + 1 < μ.parts.get i)
      (ht' : t < μ.parts.get i'), i.val + 1 = i'.val →
      (T ⟨i, ⟨t + 1, ht⟩⟩).1.val < (T ⟨i', ⟨t, ht'⟩⟩).1.val ∨
        ((T ⟨i, ⟨t + 1, ht⟩⟩).1.val = (T ⟨i', ⟨t, ht'⟩⟩).1.val ∧ (T ⟨i, ⟨t + 1, ht⟩⟩).2 = true))
    (hD : ∀ (i : Fin μ.parts.length) (h : 0 < μ.parts.get i), (T ⟨i, ⟨0, h⟩⟩).2 = false) :
    IsMSTP T := by
  have rowK : ∀ (i : Fin μ.parts.length) d t (ht : t < μ.parts.get i) (ht' : t + d < μ.parts.get i),
      (T ⟨i, ⟨t, ht⟩⟩).1.val ≤ (T ⟨i, ⟨t + d, ht'⟩⟩).1.val := by
    intro i d
    induction d with
    | zero => intro t ht ht'; exact le_refl _
    | succ d ih =>
      intro t ht ht'
      refine le_trans (ih t ht (Nat.lt_of_succ_lt ht')) ?_
      rcases hR i (t + d) ht' with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  have colK : ∀ d (i i' : Fin μ.parts.length) t t' (ht : t < μ.parts.get i)
      (ht' : t' < μ.parts.get i'), i.val + d = i'.val → i.val + t = i'.val + t' →
      (T ⟨i, ⟨t, ht⟩⟩).1.val ≤ (T ⟨i', ⟨t', ht'⟩⟩).1.val := by
    intro d
    induction d with
    | zero =>
      intro i i' t t' ht ht' h1 h2
      have : i = i' := Fin.ext (by omega)
      subst this
      have : t = t' := by omega
      subst this
      exact le_refl _
    | succ d ih =>
      intro i i' t t' ht ht' h1 h2
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hk : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
      have hg := PhiElem.part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
      rw [PhiElem.part_eq_get μ i', PhiElem.part_eq_get' μ (i.val + 1) hk] at hg
      have ht1 : s < μ.parts.get ⟨i.val + 1, hk⟩ := by omega
      have h3 := hC i ⟨i.val + 1, hk⟩ s ht ht1 rfl
      have h4 := ih ⟨i.val + 1, hk⟩ i' s t' ht1 ht' (by show i.val + 1 + d = _; omega)
        (by show i.val + 1 + s = _; omega)
      rcases h3 with h3 | ⟨h3, -⟩
      · exact h3.le.trans h4
      · exact h3.le.trans h4
  refine ⟨?_, ?_, ?_, ?_, hD⟩
  · intro i t h
    rw [cd_le_iff_fu]
    rcases hR i t h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · intro i i' t t' ht ht' hii hcol
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have : s = t' := by omega
    subst this
    rw [cd_le_iff_fu]
    rcases hC i i' s ht ht' hii with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
  · intro i t t' ht ht' htt h1 h2 habs
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    have c1 := rowK i (s - t) t ht (by omega)
    have e1 : t + (s - t) = s := by omega
    simp only [e1] at c1
    simp only [Filling.absv] at habs
    have habs' : (T ⟨i, ⟨t, ht⟩⟩).1.val = (T ⟨i, ⟨s + 1, ht'⟩⟩).1.val := by omega
    rcases hR i s ht' with h3 | ⟨-, h3⟩
    · have := lt_of_le_of_lt c1 h3
      rw [habs'] at this
      exact lt_irrefl _ this
    · simp only [Filling.pr] at h2
      rw [h3] at h2
      exact Bool.false_ne_true h2
  · intro i i' t t' ht ht' hii hcol h1 h2 habs
    have hlt : i.val < i'.val := hii
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hk : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
    have hg := PhiElem.part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
    rw [PhiElem.part_eq_get μ i', PhiElem.part_eq_get' μ (i.val + 1) hk] at hg
    have ht1 : s < μ.parts.get ⟨i.val + 1, hk⟩ := by omega
    have h4 := colK (i'.val - (i.val + 1)) ⟨i.val + 1, hk⟩ i' s t' ht1 ht'
      (by show i.val + 1 + _ = _; omega) (by show i.val + 1 + s = _; omega)
    simp only [Filling.absv] at habs
    have habs' : (T ⟨i, ⟨s + 1, ht⟩⟩).1.val = (T ⟨i', ⟨t', ht'⟩⟩).1.val := by omega
    rcases hC i ⟨i.val + 1, hk⟩ s ht ht1 rfl with h3 | ⟨-, h3⟩
    · have := lt_of_lt_of_le h3 h4
      rw [habs'] at this
      exact lt_irrefl _ this
    · simp only [Filling.pr] at h1
      rw [h3] at h1
      exact Bool.false_ne_true h1.symm

theorem levelList_mem_fu (D : Finset (ℕ × ℤ)) (c : ℕ) (v : ℕ × ℤ) :
    v ∈ levelList D c ↔ v ∈ D ∧ v.2.natAbs = c := by
  unfold levelList
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

theorem RT_surj_fu (la μ : SP) (D : Finset (ℕ × ℤ)) (hD : Admissible la μ D) :
    ∃ T ∈ SP.SOOTL la μ.parts, RT T = D := by
  classical
  obtain ⟨hsub, hlen, hloc⟩ := hD
  set V : Cell μ.parts.length (fun i => μ.parts.get i) → ℕ × ℤ :=
    fun u => (levelList D u.2.val).getD u.1.val (0, 0) with hVdef
  have hidx : ∀ (i : Fin μ.parts.length) (c : ℕ) (hc : c < μ.parts.get i),
      i.val < (levelList D c).length := by
    intro i c hc
    rw [(hlen c).1]
    exact dlen_of_cell_fu μ i hc
  have hVmem : ∀ u, V u ∈ D ∧ (V u).2.natAbs = u.2.val := by
    rintro ⟨i, ⟨c, hc⟩⟩
    exact (levelList_mem_fu D c _).1 (PhiElem.getD_mem _ _ _ (hidx i c hc))
  have hVb : ∀ u, 1 ≤ (V u).1 ∧ (V u).1 ≤ la.len ∧ u.2.val + 1 ≤ la.part ((V u).1 - 1) := by
    intro u
    have h1 := hsub (hVmem u).1
    simp only [doubled, mem_filter, mem_product, mem_Icc] at h1
    have h2 := (hVmem u).2
    refine ⟨h1.1.1.1, h1.1.1.2, ?_⟩
    rw [← h2]; exact h1.2
  let T : Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
    fun u => (⟨la.len - (V u).1, by have := hVb u; omega⟩, decide ((V u).2 < 0))
  have hTk : ∀ u, (T u).1.val = la.len - (V u).1 := fun u => rfl
  have hTp : ∀ u, (T u).2 = decide ((V u).2 < 0) := fun u => rfl
  have hpt : ∀ u, ptR_fu T u = V u := by
    intro u
    have hb := hVb u
    have hm := (hVmem u).2
    apply Prod.ext
    · show la.len + 1 - ((T u).1.val + 1) = (V u).1
      rw [hTk]; omega
    · show (if (T u).2 = true then -((u.2.val : ℕ) : ℤ) else (u.2.val : ℤ)) = (V u).2
      rw [hTp]
      rcases lt_or_ge (V u).2 0 with hs | hs
      · simp only [hs, decide_true, if_true]; omega
      · simp only [not_lt.2 hs, decide_false, Bool.false_eq_true, if_false]; omega
  have hR : ∀ (i : Fin μ.parts.length) (t : ℕ) (h : t + 1 < μ.parts.get i),
      (T ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩).1.val < (T ⟨i, ⟨t + 1, h⟩⟩).1.val ∨
        ((T ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩).1.val = (T ⟨i, ⟨t + 1, h⟩⟩).1.val ∧
          (T ⟨i, ⟨t + 1, h⟩⟩).2 = false) := by
    intro i t h
    have hl := hloc t i.val (hidx i (t + 1) h)
    dsimp only at hl
    have hx : (levelList D t).getD i.val (0, 0) = V ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩ := rfl
    have hy : (levelList D (t + 1)).getD i.val (0, 0) = V ⟨i, ⟨t + 1, h⟩⟩ := rfl
    rw [hx, hy] at hl
    have b1 := hVb ⟨i, ⟨t, Nat.lt_of_succ_lt h⟩⟩
    have b2 := hVb ⟨i, ⟨t + 1, h⟩⟩
    rw [hTk, hTk, hTp]
    rcases lt_or_eq_of_le hl.1 with h1 | h1
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have := hl.2.2.1 h1
      simp only [decide_eq_false_iff_not, not_lt]
      omega
  have hC : ∀ (i i' : Fin μ.parts.length) (t : ℕ) (ht : t + 1 < μ.parts.get i)
      (ht' : t < μ.parts.get i'), i.val + 1 = i'.val →
      (T ⟨i, ⟨t + 1, ht⟩⟩).1.val < (T ⟨i', ⟨t, ht'⟩⟩).1.val ∨
        ((T ⟨i, ⟨t + 1, ht⟩⟩).1.val = (T ⟨i', ⟨t, ht'⟩⟩).1.val ∧
          (T ⟨i, ⟨t + 1, ht⟩⟩).2 = true) := by
    intro i i' t ht ht' hii
    have hl := hloc t i.val (hidx i (t + 1) ht)
    dsimp only at hl
    have hy : (levelList D (t + 1)).getD i.val (0, 0) = V ⟨i, ⟨t + 1, ht⟩⟩ := rfl
    have hx' : (levelList D t).getD (i.val + 1) (0, 0) = V ⟨i', ⟨t, ht'⟩⟩ := by
      show _ = (levelList D t).getD i'.val (0, 0)
      rw [hii]
    have hi2 : i.val + 1 < (levelList D t).length := by rw [hii]; exact hidx i' t ht'
    rw [hy, hx'] at hl
    have b1 := hVb ⟨i, ⟨t + 1, ht⟩⟩
    have b2 := hVb ⟨i', ⟨t, ht'⟩⟩
    rw [hTk, hTk, hTp]
    rcases lt_or_eq_of_le (hl.2.1 hi2) with h1 | h1
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have := hl.2.2.2 hi2 h1
      simp only [decide_eq_true_eq]
      exact this
  have hDg : ∀ (i : Fin μ.parts.length) (h : 0 < μ.parts.get i), (T ⟨i, ⟨0, h⟩⟩).2 = false := by
    intro i h
    have hz : (V ⟨i, ⟨0, h⟩⟩).2.natAbs = 0 := (hVmem ⟨i, ⟨0, h⟩⟩).2
    rw [hTp]
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  have hM := local_mstp_fu μ T hR hC hDg
  refine ⟨T, (mem_sootl_fu la μ.parts T).2 ⟨hM, fun u _ => ?_⟩, ?_⟩
  · have hb := hVb u
    have hr : T.r u = (V u).1 := by
      show la.len - (T u).1.val = _
      rw [hTk]; omega
    have hlam : la.toStrictPart.lam (T.r u) = la.part ((V u).1 - 1) := by
      rw [hr]; rfl
    rw [hlam]
    simp only [content]
    have := hb.2.2
    omega
  · ext v
    show v ∈ univ.image (ptR_fu T) ↔ v ∈ D
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, -, rfl⟩
      rw [hpt]; exact (hVmem u).1
    · intro hv
      have hvL := (levelList_mem_fu D v.2.natAbs v).2 ⟨hv, rfl⟩
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvL
      have hk' : k < (μ.parts.filter fun p => decide (v.2.natAbs < p)).length := by
        rw [← (hlen v.2.natAbs).1]; exact hk
      refine ⟨⟨⟨k, dlen_lt_fu μ hk'⟩, ⟨v.2.natAbs, dlen_gt_fu μ hk'⟩⟩, Finset.mem_univ _, ?_⟩
      rw [hpt]
      show (levelList D v.2.natAbs).getD k (0, 0) = v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkv]

theorem zArm_ptR_fu (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    zArm la (ptR_fu T u) =
      if T.pr u then zI 0 (la.toStrictPart.lam (T.r u)) + zI 0 (content u)
      else zI (content u) (la.toStrictPart.lam (T.r u)) := by
  have hk := (T u).1.isLt
  have hlam : la.toStrictPart.lam (T.r u) = la.part (la.len + 1 - T.absv u - 1) := by
    simp only [SP.toStrictPart, Filling.r, Filling.absv]
    congr 1; omega
  rw [hlam]
  unfold zArm ptR_fu
  cases hp : T.pr u
  · simp
  · simp only [if_true]
    by_cases hc : content u = 0
    · simp [hc, zI]
    · have : ¬ (0 : ℤ) ≤ -((content u : ℕ) : ℤ) := by omega
      rw [if_neg this]
      simp [add_comm]

end REB2

open Classical in
/-- **Proposition (prop:REB).** `R` is a bijection onto the admissible diagrams, and the weights
  are arm weights; the sum is the numerator of Theorem B. -/
theorem prop_REB (la μ : SP) (h : μ.Subset la) :
    Set.BijOn (RT (la := la) (μ := μ)) ↑(SP.SOOTL la μ.parts) {D | Admissible la μ D} ∧
      numB la μ = ∑ D ∈ (doubled la).powerset.filter (Admissible la μ), ∏ v ∈ D, zArm la v := by
  constructor
  · refine ⟨fun T hT => RT_admissible_fu T (Finset.mem_coe.1 hT),
      fun T hT T' hT' he => RT_inj_fu T T' (Finset.mem_coe.1 hT) (Finset.mem_coe.1 hT') he,
      fun D hD => ?_⟩
    obtain ⟨T, hT, e⟩ := RT_surj_fu la μ D hD
    exact ⟨T, Finset.mem_coe.2 hT, e⟩
  · unfold numB
    apply Finset.sum_bij (fun T _ => RT T)
    · intro T hT
      have ha := RT_admissible_fu T hT
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ha.1, ha⟩
    · intro T hT T' hT' he
      exact RT_inj_fu T T' hT hT' he
    · intro D hD
      obtain ⟨T, hT, e⟩ := RT_surj_fu la μ D (Finset.mem_filter.1 hD).2
      exact ⟨T, hT, e⟩
    · intro T hT
      have hM : IsMSTP T := ((mem_sootl_fu la μ.parts T).1 hT).1
      show _ = ∏ v ∈ univ.image (ptR_fu T), zArm la v
      rw [Finset.prod_image (fun x _ y _ hxy => ptR_inj_fu T hM hxy)]
      apply Finset.prod_congr rfl
      intro u _
      rw [zArm_ptR_fu]

/-! ## Theorem (thm:caneq)

`F ↦ E(S_F)` embeds `E^B(λ/μ)` into the canonical tableaux of `SOOT(λ/μ)` (`thm_evac`) and
reverses the weight (`lem_evacinv`). So `|E^B| ≤ |SOOT^can|`, with strict inequality as soon as
some tableau of `SOOT(λ/μ)` has a weight that is not the reversed weight of any `S ∈ 𝒮`. In each
case of strict inequality such a tableau is `T_0` with entries of its first row lowered. -/

theorem absRows_unprimed_fu (Y : OTab) : absRows (unprimedSTab Y) = Y := by
  simp [absRows, unprimedSTab, List.map_map, Function.comp_def]

theorem wt_ofFilling_fu {n : ℕ} (μ : SP) (G : Filling n μ.parts.length (fun i => μ.parts.get i))
    (k : ℕ) : wtL (absRows (ofFilling μ.parts G)) k = wtF_st G k := by
  have e1 : wtL (absRows (ofFilling μ.parts G)) k = ∑ r : Fin μ.parts.length,
      (List.ofFn fun t : Fin (μ.parts.get r) => G.absv ⟨r, t⟩).count k := by
    simp [wtL, absRows, ofFilling, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [e1]
  unfold wtF_st
  rw [Finset.card_filter, Fintype.sum_sigma]
  simp only [PhiElem.count_ofFn]

open Classical in
theorem caneq_core_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (EB la μ).card ≤ sootCanCard la μ ∧
      ∀ T₀ ∈ SP.SOOTL la μ.parts,
        (¬ ∃ F ∈ EB la μ, ∀ k, 1 ≤ k → k ≤ la.len →
          wtL (arrayRows F) k = wtF_st T₀ (la.len + 1 - k)) →
        (EB la μ).card < sootCanCard la μ := by
  have hn : 0 < la.len := lt_of_lt_of_le hμ h.1
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  obtain ⟨hev1, hinj, -, -⟩ := thm_evac la μ h
  have hrep : ∀ F ∈ EB la μ, CanonEv.Rep_ev (shiftedEvac la.len (unprimedSTab (arrayRows F)))
      (toFilling la.len hn μ.parts (shiftedEvac la.len (unprimedSTab (arrayRows F)))) :=
    fun F hF => CanonEv.rep_of_mstp_ev hn _ (hev1 F hF).1.1 (hev1 F hF).1.2.1
  have hof : ∀ F ∈ EB la μ, ofFilling μ.parts
      (toFilling la.len hn μ.parts (shiftedEvac la.len (unprimedSTab (arrayRows F)))) =
        shiftedEvac la.len (unprimedSTab (arrayRows F)) :=
    fun F hF => (CanonEv.rep_ofFilling_ev _).unique_ev (hrep F hF)
  set Scan := (SP.SOOTL la μ.parts).filter fun T => IsCanonical (ofFilling μ.parts T) with hScan
  set Ψ : (Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) →
      Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
    fun F => toFilling la.len hn μ.parts (shiftedEvac la.len (unprimedSTab (arrayRows F))) with hΨ
  have hmem : ∀ F ∈ EB la μ, Ψ F ∈ Scan := by
    intro F hF
    rw [hScan, mem_filter]
    exact ⟨(hev1 F hF).1.2.2 hn, by rw [hΨ]; simp only; rw [hof F hF]; exact (hev1 F hF).2⟩
  have hΨinj : Set.InjOn Ψ ↑(EB la μ) := by
    intro F hF G hG hFG
    apply hinj hF hG
    show shiftedEvac la.len (unprimedSTab (arrayRows F)) =
      shiftedEvac la.len (unprimedSTab (arrayRows G))
    rw [← hof F hF, ← hof G hG]
    exact congrArg (ofFilling μ.parts) hFG
  have hcard : (EB la μ).card = ((EB la μ).image Ψ).card := (card_image_of_injOn hΨinj).symm
  have hsub : (EB la μ).image Ψ ⊆ Scan := by
    intro T hT
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hT
    exact hmem F hF
  have hSc : sootCanCard la μ = Scan.card := rfl
  refine ⟨by rw [hSc, hcard]; exact card_le_card hsub, fun T₀ hT₀ hno => ?_⟩
  have hT₁ := CanonEv.can_mem_ev la T₀ hT₀
  have hT₁S : CanonEv.can_ev T₀ ∈ Scan := by
    rw [hScan, mem_filter]
    exact ⟨hT₁.1, (CanonEv.canon_iff_ev (CanonEv.rep_ofFilling_ev _)).2 hT₁.2⟩
  have hnot : CanonEv.can_ev T₀ ∉ (EB la μ).image Ψ := by
    intro hin
    obtain ⟨F, hF, hFT⟩ := mem_image.1 hin
    apply hno
    refine ⟨F, hF, fun k hk1 hk2 => ?_⟩
    obtain ⟨hM, hC⟩ := EvacEv.arr_inMSTP_ev F (hB F hF) hn
    have hw := (lem_evacinv la.len μ _ hM hC).2.2.1 (la.len + 1 - k) (by omega) (by omega)
    rw [show la.len + 1 - (la.len + 1 - k) = k by omega, absRows_unprimed_fu] at hw
    have hFT' : ofFilling μ.parts (CanonEv.can_ev T₀) =
        shiftedEvac la.len (unprimedSTab (arrayRows F)) := by
      rw [← hof F hF]; exact congrArg (ofFilling μ.parts) hFT.symm
    rw [← hw, ← hFT', wt_ofFilling_fu]
    unfold wtF_st
    congr 1
    apply Finset.filter_congr
    intro u _
    simp only [Filling.absv, CanonEv.can_fst_ev]
  rw [hSc, hcard]
  exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => hnot (heq ▸ hT₁S)⟩)

/-- Case (b): `ℓ(μ) = ℓ(λ)` and `λ_i = μ_i` for `i ≥ 2`. -/
theorem caneq_b_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len)
    (hc : μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) :
    (EB la μ).card = sootCanCard la μ := by
  classical
  have h1 := (caneq_core_fu la μ h hμ).1
  have h2 : sootCanCard la μ ≤ SP.sootCard la μ := by
    unfold sootCanCard SP.sootCard; exact card_filter_le _ _
  have h3 := prop_soot1 la μ h hc.1 hc.2
  have h4 : 1 ≤ (EB la μ).card := Finset.card_pos.2 ⟨_, ground_mem_EB_eb la μ h hμ⟩
  omega

/-- Case 2: `ℓ(μ) = ℓ(λ) ≥ 2` and `μ_i < λ_i` for some `i ≥ 2`; the tableau `T*` of
  Theorem (thm:strict)(i). -/
theorem caneq_case2_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlen : μ.len = la.len)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < la.len) (hi3 : μ.part i < la.part i) :
    (EB la μ).card < sootCanCard la μ := by
  have hlen1 : μ.len = μ.parts.length := rfl
  have hn : 0 < la.len := by omega
  obtain ⟨p, hp2, hpn, hq, hlt⟩ : ∃ p, 2 ≤ p ∧ p ≤ la.len ∧
      (∀ q, p < q → q ≤ la.len → la.part (q - 1) = μ.part (q - 1)) ∧
      μ.part (p - 1) < la.part (p - 1) := by
    classical
    have hs := Nat.findGreatest_spec (P := fun m => μ.part m < la.part m) (m := i)
      (n := la.len - 1) (by omega) hi3
    have hg := Nat.le_findGreatest (P := fun m => μ.part m < la.part m) (m := i)
      (n := la.len - 1) (by omega) hi3
    have hb := Nat.findGreatest_le (P := fun m => μ.part m < la.part m) (la.len - 1)
    refine ⟨Nat.findGreatest (fun m => μ.part m < la.part m) (la.len - 1) + 1, by omega,
      by omega, fun q hq1 hq2 => ?_, by rw [Nat.add_sub_cancel]; exact hs⟩
    have hng : ¬ μ.part (q - 1) < la.part (q - 1) :=
      Nat.findGreatest_is_greatest (P := fun m => μ.part m < la.part m) (k := q - 1)
        (n := la.len - 1) (by omega) (by omega)
    have h1 := h.2 (q - 1)
    omega
  have hp1 : 1 ≤ p := by omega
  have hpl : p ≤ μ.parts.length := by omega
  have hJ1 : min (μ.part 0) (la.part (p - 1)) ≤ la.part (p - 1) := Nat.min_le_right _ _
  have hJ2 : min (μ.part 0) (la.part (p - 1)) ≤ μ.part 0 := Nat.min_le_left _ _
  refine (caneq_core_fu la μ h hμ).2 _ (Ti_soot_st la μ h p _ hp1 hn hpl hJ1) ?_
  rintro ⟨F, hF, hw⟩
  have hW := Ti_wt_st la μ h p _ hp1 hn hpl hJ2
  have h1 := hw p hp1 hpn
  have h2 := (lem_eqlen la μ h hlen F hF).2.2 p hp2 hpn hq hlt
  have h3 := PhiElem.part_pos μ (i := p - 1) (by omega)
  have h4 := PhiElem.part_gap μ (k := 0) (i := p - 1) (by omega) (by omega)
  unfold wtF_st at h1
  omega

/-- A letter occurs at most once in each column of `S ∈ 𝒮`; if `1` occurs, `2` misses column 1. -/
theorem arr_two_fu (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (h1 : 1 ≤ wtL (arrayRows F) 1) : wtL (arrayRows F) 2 < μ.part 0 := by
  classical
  rw [PhiElem.wtL_arrayRows_card] at h1 ⊢
  obtain ⟨v, hv⟩ := Finset.card_pos.1 h1
  rw [mem_filter] at hv
  have hv1 : v.1.val = 0 := by omega
  have hvF : (F v).val = 0 := by omega
  have hpos : 0 < μ.part 0 := by
    have hv2 : v.2.val < μ.parts.get v.1 := v.2.isLt
    have hg := PhiElem.part_eq_get μ v.1
    have ha := part_anti_fu μ (Nat.zero_le v.1.val)
    omega
  have hcard : (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) =>
      u.1.val + 1 + (F u).val = 2).card ≤ (Ico 1 (μ.part 0)).card := by
    apply Finset.card_le_card_of_injOn (fun u => u.1.val + u.2.val)
    · intro u hu
      rw [Finset.mem_coe, mem_filter] at hu
      rw [Finset.mem_coe, mem_Ico]
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      have hi := i.isLt
      have hg := PhiElem.part_eq_get μ i
      have hgap := PhiElem.part_gap μ (k := 0) (i := i.val) (Nat.zero_le _) hi
      have ht' : t < μ.parts.get i := ht
      simp only at hu ⊢
      constructor
      · by_contra hc
        have hi0 : i.val = 0 := by omega
        have ht0 : t = 0 := by omega
        subst ht0
        have hv2 : 0 < μ.parts.get i := ht
        obtain ⟨vi, ⟨vt, hvt⟩⟩ := v
        simp only at hv1 hvF
        have hiv : i = vi := Fin.ext (by omega)
        subst hiv
        have := PhiElem.row_chain hF i vt 0 ht (by rw [Nat.zero_add]; exact hvt)
        simp only [Nat.zero_add] at this
        omega
      · omega
    · intro u hu w hw huw
      rw [Finset.mem_coe, mem_filter] at hu hw
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      obtain ⟨j, ⟨s, hs⟩⟩ := w
      simp only at hu hw huw
      have key : ∀ (a b : Fin μ.parts.length) (ta tb : ℕ) (hta : ta < μ.parts.get a)
          (htb : tb < μ.parts.get b), a.val + 1 + (F ⟨a, ⟨ta, hta⟩⟩).val = 2 →
          b.val + 1 + (F ⟨b, ⟨tb, htb⟩⟩).val = 2 → a.val + ta = b.val + tb → a.val < b.val →
          False := by
        intro a b ta tb hta htb h1' h2' hcol hab
        have := hF.col_mono a b ta tb hta htb (by omega) hcol
        have h3 : (F ⟨a, ⟨ta, hta⟩⟩).val ≤ (F ⟨b, ⟨tb, htb⟩⟩).val := this
        omega
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (key i j t s ht hs hu.2 hw.2 huw hlt).elim
      · have hij : i = j := Fin.ext heq
        subst hij
        have : t = s := by omega
        subst this
        rfl
      · exact (key j i s t hs ht hw.2 hu.2 huw.symm hgt).elim
  rw [Nat.card_Ico] at hcard
  omega

/-- Subcase 3B: `2 ≤ ℓ(μ) < ℓ(λ)` and `μ_1 ≤ λ_2`: the letter `n-1` occurs `μ_1` times in
  `T_0` with the entries `n` of the first row lowered to `n-1`, and `n` still occurs. -/
theorem caneq_case3B_fu (la μ : SP) (h : μ.Subset la) (hμ : 2 ≤ μ.len) (hlt : μ.len < la.len)
    (h12 : μ.part 0 ≤ la.part 1) : (EB la μ).card < sootCanCard la μ := by
  classical
  have hl : 0 < μ.parts.length := by have : μ.len = μ.parts.length := rfl; omega
  have hlen1 : μ.len = μ.parts.length := rfl
  have hn : 0 < la.len := by omega
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  refine (caneq_core_fu la μ h (by omega)).2 _
    (Ti_soot_st la μ h 2 (μ.part 0) (by norm_num) hn (by omega) h12) ?_
  rintro ⟨F, hF, hw⟩
  have hW := Ti_wt_st la μ h 2 (μ.part 0) (by norm_num) hn (by omega) le_rfl
  have hw2 := hw 2 (by norm_num) (by omega)
  have hw1 := hw 1 le_rfl (by omega)
  -- the letter `n` still occurs in the last row
  have hlast : μ.parts.length - 1 < μ.parts.length := by omega
  have hp : 0 < μ.parts.get ⟨μ.parts.length - 1, hlast⟩ := μ.pos _ (List.get_mem _ _)
  have hn1 : 1 ≤ wtF_st (Ti_st la μ h.1 2 (μ.part 0) (by norm_num) hn) (la.len + 1 - 1) := by
    unfold wtF_st
    apply Finset.card_pos.2
    refine ⟨⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩, ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hne : Ti_st la μ h.1 2 (μ.part 0) (by norm_num) hn ⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩ =
        ground_st la μ h.1 ⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩ :=
      override_neg_st _ _ _ _ (fun hh => by have := hh.1; simp only at this; omega)
    have habs : (Ti_st la μ h.1 2 (μ.part 0) (by norm_num) hn).absv
        ⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩ =
        (ground_st la μ h.1).absv ⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩ := by
      simp only [Filling.absv, hne]
    rw [habs, ground_absv_st]
    have hf1 := PhiElem.cell_lt_f μ ⟨⟨μ.parts.length - 1, hlast⟩, ⟨0, hp⟩⟩
    have hf2 := SP.f_le μ 0
    simp only at hf1 ⊢
    omega
  have := arr_two_fu la μ F (hB F hF) (by rw [hw1]; exact hn1)
  unfold wtF_st at hw2
  rw [show la.len + 1 - 2 = la.len + 1 - 2 from rfl] at hw2
  omega

/-- `T_0` with the cell of content `c0` of the first row replaced by the unprimed letter `k+1`. -/
def Tlow_fu (la μ : SP) (h : μ.len ≤ la.len) (c0 : ℕ) (k : Fin la.len) :
    Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
  override_st (ground_st la μ h) (fun u => u.1.val = 0 ∧ u.2.val = c0) (fun _ => (k, false))

theorem Tlow_soot_fu (la μ : SP) (h : μ.Subset la) (hl : 0 < μ.parts.length) (c0 : ℕ)
    (k : Fin la.len) (hlow : k.val < la.len - μ.f c0)
    (hleft : 0 < c0 → la.len - μ.f (c0 - 1) ≤ k.val) (hflag : la.len ≤ k.val + la.f c0) :
    Tlow_fu la μ h.1 c0 k ∈ SP.SOOTL la μ.parts := by
  have hpos : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩), t = c0 →
      Tlow_fu la μ h.1 c0 k ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = (k, false) :=
    fun t ht e => override_pos_st _ _ _ _ ⟨rfl, e⟩
  have hneg : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩), t ≠ c0 →
      Tlow_fu la μ h.1 c0 k ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = ground_st la μ h.1 ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ :=
    fun t ht e => override_neg_st _ _ _ _ (fun hh => e hh.2)
  have hgk : ∀ (i : Fin μ.parts.length) (t : ℕ) (ht : t < μ.parts.get i),
      (ground_st la μ h.1 ⟨i, ⟨t, ht⟩⟩).1.val = la.len - μ.f t + i.val := fun i t ht => rfl
  have hfn : ∀ c, μ.f c ≤ la.len := fun c => (SP.f_le μ c).trans h.1
  apply modify_soot_st la μ hl (ground_st la μ h.1) _ (ground_soot_st la μ h hl)
  · intro u hu
    exact override_neg_st _ _ _ _ (fun hh => hu hh.1)
  · intro t ht
    by_cases h1 : t = c0
    · right
      rw [cd_le_iff_fu, hpos t _ h1, hneg (t + 1) ht (by omega), hgk]
      left
      have := SP.f_anti μ (show c0 ≤ t + 1 by omega)
      simp only
      omega
    · by_cases h2 : t + 1 = c0
      · right
        rw [cd_le_iff_fu, hneg t _ h1, hpos (t + 1) ht h2, hgk]
        have h3 := hleft (by omega)
        rw [← h2, Nat.add_sub_cancel] at h3
        simp only [Nat.add_zero]
        rcases lt_or_eq_of_le h3 with h4 | h4
        · left; exact h4
        · right; exact ⟨h4, Or.inr trivial⟩
      · left
        exact ⟨hneg t _ h1, hneg (t + 1) ht h2⟩
  · intro t t' ht ht' _
    by_cases h1 : t = c0
    · right
      intro hp
      simp only [Filling.pr, hpos t ht h1] at hp
      exact absurd hp (by simp)
    · by_cases h2 : t' = c0
      · right
        intro _ hp
        simp only [Filling.pr, hpos t' ht' h2] at hp
        exact absurd hp (by simp)
      · left
        exact ⟨hneg t ht h1, hneg t' ht' h2⟩
  · intro t ht i' t' ht' hi' htt'
    by_cases h1 : t = c0
    · right
      show (Tlow_fu la μ h.1 c0 k ⟨⟨0, hl⟩, ⟨t, ht⟩⟩).1.val + 1 <
        (ground_st la μ h.1 ⟨i', ⟨t', ht'⟩⟩).1.val + 1
      rw [hpos t ht h1, hgk]
      have h2 := PhiElem.f_succ_le μ t'
      have h3 := hfn t'
      have h4 := hfn c0
      rw [show t' + 1 = c0 by omega] at h2
      simp only
      omega
    · left
      exact hneg t ht h1
  · intro h0
    by_cases h1 : 0 = c0
    · simp only [Filling.pr, hpos 0 h0 h1]
    · have e : (Tlow_fu la μ h.1 c0 k).pr ⟨⟨0, hl⟩, ⟨0, h0⟩⟩ =
          (ground_st la μ h.1).pr ⟨⟨0, hl⟩, ⟨0, h0⟩⟩ := by
        simp only [Filling.pr, hneg 0 h0 h1]
      rw [e]
      exact ground_pr_false_st la μ h.1 _ (by simp)
  · intro t ht
    by_cases h1 : t = c0
    · right
      show la.len + 1 - la.f t ≤ (Tlow_fu la μ h.1 c0 k ⟨⟨0, hl⟩, ⟨t, ht⟩⟩).1.val + 1
      rw [hpos t ht h1, h1]
      simp only
      omega
    · left
      simp only [Filling.absv, hneg t ht h1]

theorem Tlow_wt_fu (la μ : SP) (h : μ.len ≤ la.len) (hl : 0 < μ.parts.length) (c0 : ℕ)
    (k : Fin la.len) (hc0 : c0 < μ.parts.get ⟨0, hl⟩) (k' : ℕ) :
    wtF_st (Tlow_fu la μ h c0 k) k' + (if la.len - μ.f c0 + 1 = k' then 1 else 0) =
      wtF_st (ground_st la μ h) k' + (if k.val + 1 = k' then 1 else 0) := by
  classical
  set c : Cell μ.parts.length (fun i => μ.parts.get i) := ⟨⟨0, hl⟩, ⟨c0, hc0⟩⟩ with hcdef
  have hTc : (Tlow_fu la μ h c0 k).absv c = k.val + 1 := by
    have : Tlow_fu la μ h c0 k c = (k, false) := override_pos_st _ _ _ _ ⟨rfl, rfl⟩
    simp only [Filling.absv, this]
  have hGc : (ground_st la μ h).absv c = la.len - μ.f c0 + 1 := by
    rw [ground_absv_st]
    show la.len - μ.f c0 + 0 + 1 = la.len - μ.f c0 + 1
    omega
  have habs : ∀ u, u ≠ c → (Tlow_fu la μ h c0 k).absv u = (ground_st la μ h).absv u := by
    intro u hu
    have : Tlow_fu la μ h c0 k u = ground_st la μ h u := by
      apply override_neg_st
      rintro ⟨h1, h2⟩
      apply hu
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      simp only at h1 h2
      have hi : i = ⟨0, hl⟩ := Fin.ext h1
      subst hi
      subst h2
      rfl
    simp only [Filling.absv, this]
  unfold wtF_st
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase univ _ (mem_univ c),
    ← Finset.add_sum_erase univ _ (mem_univ c)]
  have hrest : ∑ u ∈ univ.erase c, (if (Tlow_fu la μ h c0 k).absv u = k' then 1 else 0) =
      ∑ u ∈ univ.erase c, (if (ground_st la μ h).absv u = k' then 1 else 0) :=
    Finset.sum_congr rfl (fun u hu => by rw [habs u (Finset.ne_of_mem_erase hu)])
  rw [hrest, hTc, hGc]
  split_ifs <;> omega

theorem f_part_fu (μ : SP) (i : ℕ) (hi : i ≤ μ.len) : μ.f (μ.part i) = i := by
  have key : ∀ r, r < μ.f (μ.part i) ↔ r < i := by
    intro r
    rw [PhiElem.lt_f_iff]
    constructor
    · rintro ⟨-, h2⟩
      by_contra hc
      have := part_anti_fu μ (show i ≤ r by omega)
      omega
    · intro hr
      have hlen : μ.len = μ.parts.length := rfl
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge i μ.len with h1 | h1
      · exact SP.part_lt μ hr h1
      · have h0 : μ.part i = 0 := by
          simp only [SP.part, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
        rw [h0]
        exact PhiElem.part_pos μ (by omega)
  rcases lt_trichotomy (μ.f (μ.part i)) i with h1 | h1 | h1
  · exact absurd ((key _).2 h1) (lt_irrefl _)
  · exact h1
  · exact absurd ((key _).1 h1) (lt_irrefl _)

/-- If `λ_{i+1} < μ_i`, row `i` of every `S ∈ 𝒮` is constant `i` (rows are 0-based here). -/
theorem arr_row_fu (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (r0 : ℕ) (hr0 : r0 < μ.parts.length)
    (hlt : la.part (r0 + 1) < μ.part r0) : μ.part r0 ≤ wtL (arrayRows F) (r0 + 1) := by
  classical
  have hg : μ.part r0 = μ.parts.get ⟨r0, hr0⟩ := PhiElem.part_eq_get' μ r0 hr0
  have hpos : 0 < μ.parts.get ⟨r0, hr0⟩ := μ.pos _ (List.get_mem _ _)
  have hpl : μ.parts.get ⟨r0, hr0⟩ - 1 < μ.parts.get ⟨r0, hr0⟩ := Nat.sub_lt hpos Nat.one_pos
  have hlast : (F ⟨⟨r0, hr0⟩, ⟨μ.parts.get ⟨r0, hr0⟩ - 1, hpl⟩⟩).val = 0 := by
    by_contra hne
    have hf := (hF.fits ⟨⟨r0, hr0⟩, ⟨μ.parts.get ⟨r0, hr0⟩ - 1, hpl⟩⟩).2
    have hf' : μ.parts.get ⟨r0, hr0⟩ - 1 <
        la.part (r0 + (F ⟨⟨r0, hr0⟩, ⟨μ.parts.get ⟨r0, hr0⟩ - 1, hpl⟩⟩).val) := hf
    have ha := part_anti_fu la (i := r0 + 1)
      (j := r0 + (F ⟨⟨r0, hr0⟩, ⟨μ.parts.get ⟨r0, hr0⟩ - 1, hpl⟩⟩).val) (by omega)
    omega
  have hzero : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨r0, hr0⟩), (F ⟨⟨r0, hr0⟩, ⟨t, ht⟩⟩).val = 0 := by
    intro t ht
    have h1 := PhiElem.row_chain hF ⟨r0, hr0⟩ (μ.parts.get ⟨r0, hr0⟩ - 1 - t) t ht (by omega)
    have e : t + (μ.parts.get ⟨r0, hr0⟩ - 1 - t) = μ.parts.get ⟨r0, hr0⟩ - 1 := by omega
    simp only [e] at h1
    omega
  rw [PhiElem.wtL_arrayRows_card, hg]
  have hc : (univ : Finset (Fin (μ.parts.get ⟨r0, hr0⟩))).card = μ.parts.get ⟨r0, hr0⟩ := by simp
  rw [← hc]
  apply Finset.card_le_card_of_injOn
    (fun t : Fin (μ.parts.get ⟨r0, hr0⟩) =>
      (⟨⟨r0, hr0⟩, t⟩ : Cell μ.parts.length (fun i => μ.parts.get i)))
  · intro t _
    rw [Finset.mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h0 : (F ⟨⟨r0, hr0⟩, t⟩).val = 0 := hzero t.val t.isLt
    simp only
    omega
  · intro a _ b _ hab
    simpa using hab

/-- Subcase 3A: `ℓ(μ) < ℓ(λ)` and `λ_{i+1} < μ_i` for some `i ≤ ℓ(μ)`, `i` the largest such
  index: in `T_0` with the cell of content `μ_{i+1}` of the first row lowered to `n - i`, the
  letter `n + 1 - i` occurs only `μ_i - 1` times. -/
theorem caneq_case3A_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (i : ℕ) (hi1 : 1 ≤ i) (hil : i ≤ μ.len) (hi : la.part i < μ.part (i - 1))
    (hmax : ∀ j, i < j → j ≤ μ.len → μ.part (j - 1) ≤ la.part j) :
    (EB la μ).card < sootCanCard la μ := by
  have hl : 0 < μ.parts.length := hμ
  have hlen1 : μ.len = μ.parts.length := rfl
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  have hfi := f_part_fu μ i hil
  have hc0 : μ.part i < μ.parts.get ⟨0, hl⟩ := by
    rw [← PhiElem.part_eq_get' μ 0 hl]
    rcases Nat.lt_or_ge i μ.len with h1 | h1
    · exact SP.part_lt μ (by omega) h1
    · have h0 : μ.part i = 0 := by
        simp only [SP.part, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]; rfl
      rw [h0]; exact PhiElem.part_pos μ hl
  have hsoot : Tlow_fu la μ h.1 (μ.part i) ⟨la.len - i - 1, by omega⟩ ∈ SP.SOOTL la μ.parts := by
    apply Tlow_soot_fu la μ h hl
    · rw [hfi]; show la.len - i - 1 < la.len - i; omega
    · intro hpos
      have hil' : i < μ.parts.length := by
        by_contra hc
        have h0 : μ.part i = 0 := by
          simp only [SP.part, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
        omega
      have := (PhiElem.lt_f_iff μ i (μ.part i - 1)).2 ⟨hil', by omega⟩
      show la.len - μ.f (μ.part i - 1) ≤ la.len - i - 1
      omega
    · have hf : i < la.f (μ.part i) := by
        rw [PhiElem.lt_f_iff]
        refine ⟨by have : la.len = la.parts.length := rfl; omega, ?_⟩
        rcases Nat.lt_or_ge i μ.len with h1 | h1
        · have h2 := hmax (i + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at h2
          have h3 := SP.part_lt la (Nat.lt_add_one i) (show i + 1 < la.len by omega)
          omega
        · have h0 : μ.part i = 0 := by
            simp only [SP.part, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by omega)]; rfl
          rw [h0]
          exact PhiElem.part_pos la (by have : la.len = la.parts.length := rfl; omega)
      show la.len ≤ la.len - i - 1 + la.f (μ.part i)
      omega
  refine (caneq_core_fu la μ h hμ).2 _ hsoot ?_
  rintro ⟨F, hF, hw⟩
  have h1 := hw i hi1 (by omega)
  have h2 := arr_row_fu la μ F (hB F hF) (i - 1) (by omega)
    (by rw [show i - 1 + 1 = i by omega]; exact hi)
  rw [show i - 1 + 1 = i by omega] at h2
  have h3 := Tlow_wt_fu la μ h.1 hl (μ.part i) ⟨la.len - i - 1, by omega⟩ hc0 (la.len + 1 - i)
  have h4 := ground_wt_st la μ h.1 i hi1 (by omega)
  have h5 : wtF_st (ground_st la μ h.1) (la.len + 1 - i) = μ.part (i - 1) := h4
  rw [hfi, h5, if_pos (by omega), if_neg (by show ¬ (la.len - i - 1 + 1 = la.len + 1 - i); omega)]
    at h3
  omega

/-- One row, `λ_n < μ_1`: the row `(1, n, …, n)`. -/
theorem caneq_case1_fu (la μ : SP) (h : μ.Subset la) (hl1 : μ.len = 1)
    (hc : la.part (la.len - 1) < μ.part 0) : (EB la μ).card < sootCanCard la μ := by
  have hl : 0 < μ.parts.length := by have : μ.len = μ.parts.length := rfl; omega
  have hlen1 : μ.len = μ.parts.length := rfl
  have hn : 0 < la.len := by have := h.1; omega
  have hn2 : 2 ≤ la.len := by
    by_contra hc'
    have h0 := h.2 0
    rw [show la.len - 1 = 0 by omega] at hc
    omega
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  have hf0 : μ.f 0 = 1 := by rw [SP.f_zero]; exact hl1
  have hg0 : μ.part 0 = μ.parts.get ⟨0, hl⟩ := PhiElem.part_eq_get' μ 0 hl
  have hp0 : 0 < μ.parts.get ⟨0, hl⟩ := μ.pos _ (List.get_mem _ _)
  have hsoot : Tlow_fu la μ h.1 0 ⟨0, hn⟩ ∈ SP.SOOTL la μ.parts := by
    apply Tlow_soot_fu la μ h hl
    · rw [hf0]; show 0 < la.len - 1; omega
    · intro h0; exact absurd h0 (lt_irrefl _)
    · rw [SP.f_zero]; show la.len ≤ 0 + la.len; omega
  refine (caneq_core_fu la μ h (by omega)).2 _ hsoot ?_
  rintro ⟨F, hF, hw⟩
  have h1 := hw la.len (by omega) le_rfl
  have h3 := Tlow_wt_fu la μ h.1 hl 0 ⟨0, hn⟩ hp0 (la.len + 1 - la.len)
  rw [hf0, if_neg (by omega), if_pos (by show 0 + 1 = la.len + 1 - la.len; omega)] at h3
  have h4 : 1 ≤ wtL (arrayRows F) la.len := by omega
  rw [PhiElem.wtL_arrayRows_card] at h4
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h4
  rw [mem_filter] at hu
  obtain ⟨i, ⟨t, ht⟩⟩ := u
  have hi0 : i = ⟨0, hl⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi0
  have hFu : (F ⟨⟨0, hl⟩, ⟨t, ht⟩⟩).val = la.len - 1 := by
    have := hu.2; simp only at this; omega
  have hpl : μ.parts.get ⟨0, hl⟩ - 1 < μ.parts.get ⟨0, hl⟩ := Nat.sub_lt hp0 Nat.one_pos
  have hch := PhiElem.row_chain (hB F hF) ⟨0, hl⟩ (μ.parts.get ⟨0, hl⟩ - 1 - t) t ht
    (by have : t < μ.parts.get ⟨0, hl⟩ := ht; omega)
  have e : t + (μ.parts.get ⟨0, hl⟩ - 1 - t) = μ.parts.get ⟨0, hl⟩ - 1 := by
    have : t < μ.parts.get ⟨0, hl⟩ := ht
    omega
  simp only [e] at hch
  have hb := (F ⟨⟨0, hl⟩, ⟨μ.parts.get ⟨0, hl⟩ - 1, hpl⟩⟩).isLt
  have hf := ((hB F hF).fits ⟨⟨0, hl⟩, ⟨μ.parts.get ⟨0, hl⟩ - 1, hpl⟩⟩).2
  have hf' : μ.parts.get ⟨0, hl⟩ - 1 <
      la.part (0 + (F ⟨⟨0, hl⟩, ⟨μ.parts.get ⟨0, hl⟩ - 1, hpl⟩⟩).val) := hf
  have hval : (F ⟨⟨0, hl⟩, ⟨μ.parts.get ⟨0, hl⟩ - 1, hpl⟩⟩).val = la.len - 1 := by omega
  rw [hval, Nat.zero_add] at hf'
  omega

/-- A canonical one-row tableau is unprimed. -/
theorem onerow_unprimed_fu {n : ℕ} (μ : SP) (hl1 : μ.parts.length = 1)
    (T : Filling n μ.parts.length (fun i => μ.parts.get i)) (hM : IsMSTP T)
    (hC : CanonEv.CanF_ev T) : ∀ u, (T u).2 = false := by
  classical
  rintro ⟨i, ⟨t, ht⟩⟩
  by_cases hfo : CanonEv.FO_ev T ⟨i, ⟨t, ht⟩⟩
  · exact hC _ hfo
  · unfold CanonEv.FO_ev at hfo
    push_neg at hfo
    obtain ⟨⟨j, ⟨s, hs⟩⟩, hv1, hv2⟩ := hfo
    unfold CanonEv.Prec_ev at hv2
    simp only at hv2
    have hj : j = i := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hj
    have hst : s < t := by
      rcases hv2 with h | h
      · exact absurd h (lt_irrefl _)
      · exact h.2
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have ht0 : t' + 1 < μ.parts.get j := ht
    have c1 := CanonEv.row_abs_mono_ev T hM j (t' - s) s hs (by omega)
    have e : s + (t' - s) = t' := by omega
    simp only [e] at c1
    have c2 := absv_le_of_cd_le T _ _ (hM.row_mono j t' ht)
    exact (lem_diag_a μ T hM).1 j t' ht (le_antisymm c2 (by rw [← hv1]; exact c1))

open Classical in
/-- Case (a): one row and `μ_1 ≤ λ_n`. -/
theorem caneq_a_fu (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hl1 : μ.len = 1)
    (hc : μ.part 0 ≤ la.part (la.len - 1)) : (EB la μ).card = sootCanCard la μ := by
  have hlen1 : μ.parts.length = 1 := hl1
  refine le_antisymm (caneq_core_fu la μ h hμ).1 ?_
  unfold sootCanCard
  apply Finset.card_le_card_of_injOn (fun T u => (T u).1)
  · intro T hT
    rw [Finset.mem_coe, mem_filter] at hT
    have hM : IsMSTP T := ((mem_sootl_fu la μ.parts T).1 hT.1).1
    rw [Finset.mem_coe]
    simp only [EB, mem_filter, mem_univ, true_and]
    refine ⟨fun i t ht => ?_, fun i i' t t' ht ht' hii _ => ?_, fun u => ?_⟩
    · have := absv_le_of_cd_le T _ _ (hM.row_mono i t ht)
      simp only [Filling.absv] at this
      show (T _).1.val ≤ (T _).1.val
      omega
    · have := i'.isLt
      omega
    · have hk := (T u).1.isLt
      have hu1 : u.1.val = 0 := by have := u.1.isLt; omega
      have hu2 : u.2.val < μ.parts.get u.1 := u.2.isLt
      have hg := PhiElem.part_eq_get μ u.1
      rw [hu1] at hg
      have ha := part_anti_fu la (i := (T u).1.val) (j := la.len - 1) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hu1, Nat.zero_add]
      omega
  · intro T hT T' hT' hTT'
    rw [Finset.mem_coe, mem_filter] at hT hT'
    have hM : IsMSTP T := ((mem_sootl_fu la μ.parts T).1 hT.1).1
    have hM' : IsMSTP T' := ((mem_sootl_fu la μ.parts T').1 hT'.1).1
    have hC := (CanonEv.canon_iff_ev (CanonEv.rep_ofFilling_ev T)).1 hT.2
    have hC' := (CanonEv.canon_iff_ev (CanonEv.rep_ofFilling_ev T')).1 hT'.2
    funext u
    apply Prod.ext
    · exact congrFun hTT' u
    · rw [onerow_unprimed_fu μ hlen1 T hM hC u, onerow_unprimed_fu μ hlen1 T' hM' hC' u]

/-- **Theorem (thm:caneq).** Derived from `thm_evac` and `lem_evacinv` (the embedding of `E^B`
  into the canonical tableaux and weight reversal), `prop_soot1`, `lem_eqlen` and explicit
  tableaux: `T*` of Theorem (thm:strict)(i) and `T_0` with a first-row entry lowered. -/
theorem thm_caneq (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (EB la μ).card = sootCanCard la μ ↔
      (μ.len = 1 ∧ μ.part 0 ≤ la.part (la.len - 1)) ∨
        (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
  constructor
  · intro heq
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hca, hcb⟩ := hc
    have hstrict : (EB la μ).card < sootCanCard la μ := by
      rcases Nat.lt_or_ge μ.len la.len with hlt | hge
      · by_cases hl1 : μ.len = 1
        · exact caneq_case1_fu la μ h hl1 (by
            by_contra h'
            exact hca ⟨hl1, by omega⟩)
        · by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ μ.len ∧ la.part i < μ.part (i - 1)
          · classical
            obtain ⟨i, hi1, hi2, hi3⟩ := hex
            have hs := Nat.findGreatest_spec
              (P := fun m => 1 ≤ m ∧ la.part m < μ.part (m - 1)) (m := i) (n := μ.len) hi2
              ⟨hi1, hi3⟩
            have hb := Nat.findGreatest_le
              (P := fun m => 1 ≤ m ∧ la.part m < μ.part (m - 1)) μ.len
            refine caneq_case3A_fu la μ h hμ hlt _ hs.1 hb hs.2 (fun j hj1 hj2 => ?_)
            have hng := Nat.findGreatest_is_greatest
              (P := fun m => 1 ≤ m ∧ la.part m < μ.part (m - 1)) (k := j) (n := μ.len) hj1 hj2
            by_contra hlt'
            exact hng ⟨by omega, by omega⟩
          · have h12 : μ.part 0 ≤ la.part 1 := by
              by_contra h'
              exact hex ⟨1, le_rfl, by omega, by simpa using (not_le.1 h')⟩
            exact caneq_case3B_fu la μ h (by omega) hlt h12
      · have hlen : μ.len = la.len := le_antisymm h.1 hge
        have hex : ∃ i, 1 ≤ i ∧ i < la.len ∧ la.part i ≠ μ.part i := by
          by_contra h'
          push_neg at h'
          exact hcb ⟨hlen, h'⟩
        obtain ⟨i, hi1, hi2, hi3⟩ := hex
        have := h.2 i
        exact caneq_case2_fu la μ h hμ hlen i hi1 hi2 (by omega)
    omega
  · rintro (⟨hl1, hc⟩ | hc)
    · exact caneq_a_fu la μ h hμ hl1 hc
    · exact caneq_b_fu la μ h hμ hc

/-! ## Lemma (lem:U): Worley–Sagan insertion -/

/-- One Worley–Sagan (shifted) insertion step sequence into an unmarked shifted tableau (row `i`
  occupies the columns `i, i+1, …`). Row mode (`col = false`): `x` bumps the leftmost entry `> x`
  of row `i`; the bumped entry goes to row `i + 1`, or, if it was on the main diagonal, to the
  next column in column mode. Column mode: `x` bumps the topmost entry `> x` of column `i`, which
  goes to column `i + 1`. An entry that bumps nothing is put at the end of its row / column. -/
def wsAux_fu : ℕ → OTab → ℕ → Bool → ℕ → OTab
  | 0, P, _, _, _ => P
  | f + 1, P, x, false, i =>
    match (P.getD i []).findIdx? (fun y => decide (x < y)) with
    | none => appendAt P i x
    | some p =>
      if p = 0 then
        wsAux_fu f (P.set i ((P.getD i []).set p x)) ((P.getD i []).getD p 0) true (i + 1)
      else wsAux_fu f (P.set i ((P.getD i []).set p x)) ((P.getD i []).getD p 0) false (i + 1)
  | f + 1, P, x, true, c =>
    match (List.range (c + 1)).find? (fun r => decide (c - r < (P.getD r []).length ∧
        x < (P.getD r []).getD (c - r) 0)) with
    | some r =>
      wsAux_fu f (P.set r ((P.getD r []).set (c - r) x)) ((P.getD r []).getD (c - r) 0) true (c + 1)
    | none =>
      appendAt P ((List.range (c + 1)).filter
        (fun r => decide (c - r < (P.getD r []).length))).length x

/-- Worley–Sagan insertion of `x` into `P`. -/
def wsInsert_fu (P : OTab) (x : ℕ) : OTab :=
  wsAux_fu (P.length + (P.getD 0 []).length + 3) P x false 0

/-- The Worley–Sagan insertion tableau `P_WS(v)`. -/
def Pws_fu (v : List ℕ) : OTab := v.foldl wsInsert_fu []

/-- Restriction of a tableau to the entries `≤ b`. -/
def restr_fu (b : ℕ) (P : OTab) : OTab :=
  (P.map fun row => row.filter fun e => decide (e ≤ b)).filter (· ≠ [])

/-- A hook word: strictly decreasing, then strictly increasing. -/
def isHook_fu : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    if a > b then isHook_fu (b :: rest) else (b :: rest).Pairwise (· < ·) && decide (a < b)

/-- Length of a longest hook subword. -/
def longestHook_fu (u : List ℕ) : ℕ :=
  ((u.sublists.filter isHook_fu).map List.length).foldr max 0

/-! ### Cited facts on Worley–Sagan insertion

Checked with `#eval` on all 873 permutations of length `≤ 6` (`Pws_fu` itself was checked against
Haiman's Thm 6.10, `P_WS(v) = Q_mix(v⁻¹)`, on the same set). -/

/-- **Cited** — B. Sagan, *Shifted tableaux, Schur Q-functions, and a conjecture of R. Stanley*,
  JCTA 45 (1987), §3–4; D. Worley, *A theory of shifted Young tableaux*, MIT thesis (1984): the
  insertion tableau of a permutation is a standard shifted tableau. -/
theorem sagan_worley_Pws_std_cited (v : List ℕ) (hv : v.Perm (List.range' 1 v.length)) :
    ∃ ν : SP, IsStdShifted_ev ν.parts (Pws_fu v) := by
  sorry

/-- **Cited** — M. Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50
  (1989), Cor. 6.3 with Rem. 5.6 (and Cor. 5.5): the shifted rectification of a standard tableau
  `Q`, translated into the shifted plane, is the Worley–Sagan insertion tableau of its row
  reading word. (`rectOrd` keeps one, possibly empty, row for each row of `Q`.) The shape `l` must
  be a partition: `IsSYTord` alone does not force this, and the statement fails for
  `l = [1, 2]`, `Q = [[1], [2, 3]]`. -/
theorem haiman_rect_Pws_cited (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (Q : OTab) (hQ : IsSYTord l Q) :
    (rectOrd Q).filter (· ≠ []) = Pws_fu (readingWord Q) := by
  sorry

/-- **Cited** — Haiman, loc. cit., Cor. 6.3: a standard shifted tableau is the Worley–Sagan
  insertion tableau of its own row reading word. -/
theorem haiman_Pws_reading_cited (ν : SP) (T : OTab) (hT : IsStdShifted_ev ν.parts T) :
    Pws_fu (readingWord T) = T := by
  sorry

/-- **Cited** — Haiman, loc. cit., Prop. 3.3 with Rem. 6.5: Worley–Sagan insertion commutes with
  restriction to an initial segment `{1, …, b}` of the letters. -/
theorem haiman_Pws_restrict_cited (v : List ℕ) (hv : v.Perm (List.range' 1 v.length)) (b : ℕ) :
    restr_fu b (Pws_fu v) = Pws_fu (v.filter fun e => decide (e ≤ b)) := by
  sorry

/-- **Cited** — Haiman, loc. cit., Thm. 6.10 (`P_WS(v) = Q_mix(v⁻¹)`) with L. Serrano, *The
  shifted plactic monoid*, Math. Z. 266 (2010), Thm. 2.25 (as quoted in the note): the first row
  of `P_WS(v)` has the length of a longest hook subword of `v⁻¹`. -/
theorem haiman_serrano_hook_cited (v : List ℕ) (hv : v.Perm (List.range' 1 v.length)) :
    ((Pws_fu v).getD 0 []).length = longestHook_fu (invPerm_eb v) := by
  sorry

/-! ### The row-superstandard tableau -/

theorem ss_cons_fu (a : ℕ) (l : List ℕ) :
    superstandard (a :: l) =
      List.range' 1 a :: (superstandard l).map fun row => row.map (· + a) := by
  unfold superstandard
  rw [List.length_cons, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.range'_eq_map_range]
    apply List.map_congr_left
    intro t _
    simp [partialSum]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.getD_cons_succ, List.map_map]
    apply List.map_congr_left
    intro t _
    simp [partialSum, List.take_succ_cons]; omega

theorem ss_mem_gt_fu (a : ℕ) (l : List ℕ) :
    ∀ row ∈ (superstandard l).map (fun row => row.map (· + a)), ∀ e ∈ row, a < e := by
  intro row hrow e he
  simp only [List.mem_map] at hrow
  obtain ⟨r, hr, rfl⟩ := hrow
  simp only [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  have : 1 ≤ x := by
    simp only [superstandard, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, -, rfl⟩ := hx
    omega
  omega

theorem filter_range'_fu (a b : ℕ) (hb : b ≤ a) :
    (List.range' 1 a).filter (fun e => decide (e ≤ b)) = List.range' 1 b := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  rw [← List.range'_append_1, List.filter_append]
  have h1 : (List.range' 1 b).filter (fun e => decide (e ≤ b)) = List.range' 1 b := by
    apply List.filter_eq_self.2
    intro x hx
    rw [List.mem_range'_1] at hx
    simp; omega
  have h2 : (List.range' (1 + b) d).filter (fun e => decide (e ≤ b)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    rw [List.mem_range'_1] at hx
    simp; omega
  rw [h1, h2, List.append_nil]

theorem restr_ss_fu (a : ℕ) (l : List ℕ) (b : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ a) :
    restr_fu b (superstandard (a :: l)) = [List.range' 1 b] := by
  rw [ss_cons_fu]
  unfold restr_fu
  rw [List.map_cons, filter_range'_fu a b hb, List.filter_cons_of_pos (by
    simp; omega)]
  congr 1
  apply List.filter_eq_nil_iff.2
  intro row hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
  have hnil : r.filter (fun e => decide (e ≤ b)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro e he
    have := ss_mem_gt_fu a l r hr e he
    simp; omega
  simp [hnil]

/-! ### Explicit insertions -/

theorem ws_append_fu (P : OTab) (x : ℕ) (h : ∀ y ∈ P.getD 0 [], y < x) :
    wsInsert_fu P x = appendAt P 0 x := by
  unfold wsInsert_fu
  rw [show P.length + (P.getD 0 []).length + 3 = (P.length + (P.getD 0 []).length + 2) + 1 from rfl,
    wsAux_fu]
  have : (P.getD 0 []).findIdx? (fun y => decide (x < y)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro y hy
    have := h y hy
    simp; omega
  rw [this]

theorem Pws_b12_fu (b : ℕ) (hb : 3 ≤ b) : Pws_fu [b, 1, 2] = [[1, 2], [b]] := by
  have h1 : (1 : ℕ) < b := by omega
  have h2 : (2 : ℕ) < b := by omega
  simp [Pws_fu, wsInsert_fu, wsAux_fu, appendAt, List.findIdx?_cons, List.range_succ,
    List.find?_cons, List.filter_cons, h1, h2]

theorem Pws_b1k_fu (b : ℕ) (hb : 3 ≤ b) : ∀ k, 2 + k < b →
    Pws_fu ([b, 1, 2] ++ List.range' 3 k) = [List.range' 1 (2 + k), [b]] := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [List.range'_zero, List.append_nil, Pws_b12_fu b hb]
    rfl
  | succ k ih =>
    intro hk
    rw [List.range'_concat, ← List.append_assoc]
    unfold Pws_fu at ih ⊢
    rw [List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ws_append_fu _ _ (by
      intro y hy
      simp only [List.getD_cons_zero, List.mem_range'_1] at hy
      omega)]
    simp only [appendAt, List.length_cons, List.length_nil, List.getD_cons_zero]
    rw [show 2 + (k + 1) = (2 + k) + 1 from by omega, List.range'_concat]
    simp <;> omega

theorem Pws_b_fu (b : ℕ) (hb : 3 ≤ b) :
    Pws_fu ([b] ++ List.range' 1 (b - 1)) = [List.range' 1 (b - 1), [b]] := by
  have e : [b] ++ List.range' 1 (b - 1) = [b, 1, 2] ++ List.range' 3 (b - 3) := by
    have : List.range' 1 (b - 1) = List.range' 1 2 ++ List.range' 3 (b - 3) := by
      rw [show b - 1 = 2 + (b - 3) by omega, ← List.range'_append_1]
    rw [this]; rfl
  rw [e, Pws_b1k_fu b hb (b - 3) (by omega), show 2 + (b - 3) = b - 1 by omega]

/-! ### Elementary facts on lists and standard tableaux -/

theorem mono_of_step_fu (l : List ℕ)
    (h : ∀ t, t + 1 < l.length → l.getD t 0 < l.getD (t + 1) 0) :
    ∀ d s, s + d + 1 < l.length → l.getD s 0 < l.getD (s + d + 1) 0 := by
  intro d
  induction d with
  | zero => intro s hs; exact h s hs
  | succ d ih =>
    intro s hs
    exact lt_trans (ih s (by omega)) (h (s + d + 1) hs)

theorem pairwise_of_step_fu (l : List ℕ)
    (h : ∀ t, t + 1 < l.length → l.getD t 0 < l.getD (t + 1) 0) : l.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := mono_of_step_fu l h (j - i - 1) i (by omega)
  rw [show i + (j - i - 1) + 1 = j by omega, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj] at this
  exact this

theorem eq_of_sorted_mem_fu (l l' : List ℕ) (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  have hnd : l.Nodup := h.imp (fun {a b} hab => ne_of_lt hab)
  have hnd' : l'.Nodup := h'.imp (fun {a b} hab => ne_of_lt hab)
  have hperm : l.Perm l' := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnd hnd'
    ext x; simp [hm]
  exact List.Perm.eq_of_pairwise (le := fun a b => a < b)
    (fun a b _ _ h1 h2 => absurd h2 (lt_asymm h1)) h h' hperm

theorem mem_readingWord_fu (Q : OTab) (x : ℕ) : x ∈ readingWord Q ↔ ∃ row ∈ Q, x ∈ row := by
  simp [readingWord]

theorem readingWord_cons_fu (R : List ℕ) (rest : OTab) :
    readingWord (R :: rest) = readingWord rest ++ R := by
  simp [readingWord]

theorem le_foldr_max_fu (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem le_longestHook_fu (u s : List ℕ) (hs : s.Sublist u) (hh : isHook_fu s = true) :
    s.length ≤ longestHook_fu u := by
  unfold longestHook_fu
  apply le_foldr_max_fu
  exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_sublists.2 hs, hh⟩, rfl⟩

theorem sorted_sublist_range_fu (J : List ℕ) (N : ℕ) (hJ : J.Pairwise (· < ·))
    (hb : ∀ x ∈ J, x < N) : J.Sublist (List.range N) := by
  have : J = (List.range N).filter (fun x => decide (x ∈ J)) := by
    apply eq_of_sorted_mem_fu _ _ hJ (List.Pairwise.filter _ List.pairwise_lt_range)
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨hb x h, h⟩, fun h => h.2⟩
  rw [this]
  exact List.filter_sublist

theorem isHook_dec_inc_fu (p1 p2 c : ℕ) (L : List ℕ) (h1 : p2 < p1) (h2 : p2 < c)
    (hL : (c :: L).Pairwise (· < ·)) : isHook_fu (p1 :: p2 :: c :: L) = true := by
  have h3 : ¬ c < p2 := by omega
  simp [isHook_fu, h1, h2, h3, hL]

/-- **Step 1 of Lemma (lem:U)**: the first row of `Q` is `1, 2, …, μ_1`. -/
theorem first_row_fu (μ : SP) (m : ℕ) (tl : List ℕ) (hμ : μ.parts = m :: tl) (R : List ℕ)
    (rest : OTab) (hQ : IsSYTord μ.parts (R :: rest))
    (hP : Pws_fu (readingWord (R :: rest)) = superstandard μ.parts) : R = List.range' 1 m := by
  obtain ⟨hshape, hperm, hrow, hcol⟩ := hQ
  have hRlen : R.length = m := by
    rw [hμ] at hshape
    simp only [shapeOf, List.map_cons, List.cons.injEq] at hshape
    exact hshape.1
  have hm0 : 0 < m := by
    have := μ.pos m (by rw [hμ]; exact List.mem_cons_self)
    exact this
  rw [readingWord_cons_fu] at hperm hP
  set A := readingWord rest with hA
  set N := μ.parts.sum with hN
  have hmN : m ≤ N := by rw [hN, hμ, List.sum_cons]; omega
  have hlen : (A ++ R).length = N := by rw [hperm.length_eq, List.length_range']
  have hnd : (A ++ R).Nodup := hperm.nodup_iff.2 (List.nodup_range' ..)
  have hRnd : R.Nodup := (List.nodup_append.1 hnd).2.1
  have hdisj : ∀ a ∈ A, ∀ b ∈ R, a ≠ b := (List.nodup_append.1 hnd).2.2
  have hpos : ∀ x, x ∈ A ++ R ↔ 1 ≤ x ∧ x ≤ N := by
    intro x
    rw [hperm.mem_iff, List.mem_range'_1]; omega
  have hRpw : R.Pairwise (· < ·) := by
    apply pairwise_of_step_fu
    intro t ht
    have := hrow 0 t (by simpa using ht)
    simpa using this
  have hshape' : ∀ a, ((R :: rest).getD a []).length = μ.part a := len_getD_fu _ μ.parts hshape
  -- `1` lies in the first row
  have h1R : 1 ∈ R := by
    have h1 : 1 ∈ A ++ R := (hpos 1).2 ⟨le_rfl, by omega⟩
    rcases List.mem_append.1 h1 with h1A | h1R
    · exfalso
      obtain ⟨row, hrow', h1row⟩ := (mem_readingWord_fu rest 1).1 h1A
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow'
      obtain ⟨t, ht, ht1⟩ := List.getElem_of_mem h1row
      have hrowi : (R :: rest).getD (i + 1) [] = rest[i] := by
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hi]
      have hc := hcol i t (by rw [hrowi]; exact ht)
      rw [hrowi, List.getD_eq_getElem _ _ ht, ht1] at hc
      have hl1 := hshape' i
      have hl2 := hshape' (i + 1)
      rw [hrowi] at hl2
      have ha := part_anti_fu μ (Nat.le_add_right i 1)
      have ht' : t < ((R :: rest).getD i []).length := by omega
      have hmem : ((R :: rest).getD i []).getD t 0 ∈ A ++ R := by
        have h2 : ((R :: rest).getD i []).getD t 0 ∈ (R :: rest).getD i [] :=
          PhiElem.getD_mem _ _ t ht'
        have h3 : (R :: rest).getD i [] ∈ R :: rest := by
          apply PhiElem.getD_mem
          by_contra hc'
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht'
          simp at ht'
        rcases List.mem_cons.1 h3 with h4 | h4
        · rw [h4] at h2 ⊢; exact List.mem_append_right _ h2
        · exact List.mem_append_left _ ((mem_readingWord_fu rest _).2 ⟨_, h4, h2⟩)
      have := ((hpos _).1 hmem).1
      omega
    · exact h1R
  -- every `j ≤ m` lies in the first row
  have key : ∀ j, 1 ≤ j → j ≤ m → j ∈ R := by
    by_contra hcon
    push_neg at hcon
    have hex : ∃ j, 1 ≤ j ∧ j ≤ m ∧ j ∉ R := hcon
    classical
    obtain ⟨b, ⟨hb1, hbm, hbR⟩, hmin'⟩ : ∃ b, (1 ≤ b ∧ b ≤ m ∧ b ∉ R) ∧
        ∀ j, j < b → ¬ (1 ≤ j ∧ j ≤ m ∧ j ∉ R) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hmin : ∀ j, 1 ≤ j → j < b → j ∈ R := by
      intro j hj1 hjb
      by_contra hc
      exact hmin' j hjb ⟨hj1, by omega, hc⟩
    have hb2 : 2 ≤ b := by
      by_contra hc
      have : b = 1 := by omega
      rw [this] at hbR
      exact hbR h1R
    have hbA : b ∈ A := by
      have : b ∈ A ++ R := (hpos b).2 ⟨hb1, by omega⟩
      exact (List.mem_append.1 this).resolve_right hbR
    -- the reading word restricted to `≤ b`
    have hRf : R.filter (fun e => decide (e ≤ b)) = List.range' 1 (b - 1) := by
      apply eq_of_sorted_mem_fu _ _ (List.Pairwise.filter _ hRpw) List.pairwise_lt_range'
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_range'_1]
      constructor
      · rintro ⟨hx, hxb⟩
        have h1 := ((hpos x).1 (List.mem_append_right _ hx)).1
        have : x ≠ b := fun h => hbR (h ▸ hx)
        omega
      · rintro ⟨hx1, hx2⟩
        exact ⟨hmin x hx1 (by omega), by omega⟩
    have hAf : A.filter (fun e => decide (e ≤ b)) = [b] := by
      have hndf : (A.filter (fun e => decide (e ≤ b))).Nodup :=
        (List.nodup_append.1 hnd).1.filter _
      apply List.perm_singleton.1
      apply List.perm_of_nodup_nodup_toFinset_eq hndf (List.nodup_singleton b)
      ext x
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨hx, hxb⟩
        by_contra hne
        have h1 := ((hpos x).1 (List.mem_append_left _ hx)).1
        exact hdisj x hx x (hmin x h1 (by omega)) rfl
      · rintro rfl
        exact ⟨hbA, le_rfl⟩
    have hfil : (A ++ R).filter (fun e => decide (e ≤ b)) = [b] ++ List.range' 1 (b - 1) := by
      rw [List.filter_append, hAf, hRf]
    have hres := haiman_Pws_restrict_cited (A ++ R) (by rw [hlen]; exact hperm) b
    rw [hP, hμ, restr_ss_fu m tl b hb1 hbm, hfil] at hres
    rcases Nat.lt_or_ge 2 b with hb3 | hb3
    · rw [Pws_b_fu b hb3] at hres
      have := congrArg List.length hres
      simp at this
    · -- `b = 2`: a hook subword of `v⁻¹` of length `m + 1`
      have hb : b = 2 := by omega
      subst hb
      obtain ⟨r0, R', rfl⟩ : ∃ r0 R', R = r0 :: R' := List.exists_cons_of_length_pos (by omega)
      rw [List.pairwise_cons] at hRpw
      have hr0 : r0 = 1 := by
        rcases List.mem_cons.1 h1R with h | h
        · exact h.symm
        · have h1 := hRpw.1 1 h
          have h2 := ((hpos r0).1 (List.mem_append_right _ List.mem_cons_self)).1
          omega
      subst hr0
      have hR'3 : ∀ x ∈ R', 3 ≤ x := by
        intro x hx
        have h1 := hRpw.1 x hx
        have : x ≠ 2 := fun h => hbR (h ▸ List.mem_cons_of_mem _ hx)
        omega
      have hR'N : ∀ x ∈ R', x ≤ N := fun x hx =>
        ((hpos x).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hx))).2
      have hR'len : R'.length + 1 = m := by simpa using hRlen
      obtain ⟨c, R'', rfl⟩ : ∃ c R'', R' = c :: R'' := List.exists_cons_of_length_pos (by omega)
      -- positions in the reading word
      have h1A : (1 : ℕ) ∉ A := fun h => hdisj 1 h 1 List.mem_cons_self rfl
      have hp1 : (A ++ 1 :: c :: R'').idxOf 1 = A.length := by
        rw [List.idxOf_append_of_notMem h1A, List.idxOf_cons_self]; rfl
      have hp2 : (A ++ 1 :: c :: R'').idxOf 2 < A.length := by
        rw [List.idxOf_append_of_mem hbA]
        exact List.idxOf_lt_length_of_mem hbA
      have hpx : ∀ x ∈ c :: R'', (A ++ 1 :: c :: R'').idxOf x =
          A.length + 1 + (c :: R'').idxOf x := by
        intro x hx
        have hxA : x ∉ A := fun h => hdisj x h x (List.mem_cons_of_mem _ hx) rfl
        have hx1 : x ≠ 1 := by have := hR'3 x hx; omega
        rw [List.idxOf_append_of_notMem hxA, List.idxOf_cons_ne _ (Ne.symm hx1)]
        omega
      have hR'nd : (c :: R'').Nodup := (List.nodup_cons.1 hRnd).2
      have hidx : (c :: R'').Pairwise (fun x y => (c :: R'').idxOf x < (c :: R'').idxOf y) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hR'nd.idxOf_getElem i hi, hR'nd.idxOf_getElem j hj]
        exact hij
      -- the subword
      have hJpw : ((0 : ℕ) :: 1 :: (c :: R'').map (· - 1)).Pairwise (· < ·) := by
        rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · norm_num
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            have := hR'3 x hx; omega
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          have := hR'3 x hx; omega
        · rw [List.pairwise_map]
          exact hRpw.2.imp_of_mem (fun {x y} hx hy hxy => by
            have := hR'3 x hx; omega)
      have hJsub := sorted_sublist_range_fu _ N hJpw (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            have := hR'3 y hy
            have := hR'N y hy
            omega)
      have hsub := hJsub.map (fun i => (A ++ 1 :: c :: R'').idxOf (i + 1) + 1)
      have hinv : (List.range N).map (fun i => (A ++ 1 :: c :: R'').idxOf (i + 1) + 1) =
          invPerm_eb (A ++ 1 :: c :: R'') := by
        unfold invPerm_eb; rw [hlen]
      rw [hinv] at hsub
      have hJmap : ((0 : ℕ) :: 1 :: (c :: R'').map (· - 1)).map
          (fun i => (A ++ 1 :: c :: R'').idxOf (i + 1) + 1) =
          (A.length + 1) :: ((A ++ 1 :: c :: R'').idxOf 2 + 1) ::
            (c :: R'').map (fun x => (A ++ 1 :: c :: R'').idxOf x + 1) := by
        rw [List.map_cons, List.map_cons, List.map_map]
        congr 1
        · rw [show (0 : ℕ) + 1 = 1 from rfl, hp1]
        · congr 1
          apply List.map_congr_left
          intro x hx
          have := hR'3 x hx
          simp only [Function.comp_apply]
          rw [show x - 1 + 1 = x by omega]
      have hL : ((c :: R'').map (fun x => (A ++ 1 :: c :: R'').idxOf x + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hidx.imp_of_mem (fun {x y} hx hy hxy => by
          rw [hpx x hx, hpx y hy]; omega)
      have hhook : isHook_fu ((A.length + 1) :: ((A ++ 1 :: c :: R'').idxOf 2 + 1) ::
          (c :: R'').map (fun x => (A ++ 1 :: c :: R'').idxOf x + 1)) = true := by
        rw [List.map_cons] at hL ⊢
        apply isHook_dec_inc_fu _ _ _ _ (by omega) _ hL
        rw [hpx c List.mem_cons_self]
        omega
      rw [hJmap] at hsub
      have hle := le_longestHook_fu _ _ hsub hhook
      have hce := haiman_serrano_hook_cited (A ++ 1 :: c :: R'') (by rw [hlen]; exact hperm)
      rw [hP, hμ, ss_cons_fu] at hce
      simp only [List.getD_cons_zero, List.length_range', List.length_cons, List.length_map] at hce hle
      simp only [List.length_cons] at hR'len
      omega
  -- conclusion
  apply eq_of_sorted_mem_fu _ _ hRpw List.pairwise_lt_range'
  have hsub : (List.range' 1 m).toFinset ⊆ R.toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_range'_1] at hx
    exact List.mem_toFinset.2 (key x hx.1 (by omega))
  have hcard : R.toFinset.card ≤ (List.range' 1 m).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range' ..), List.length_range']
    exact (List.toFinset_card_le R).trans hRlen.le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x
  rw [← List.mem_toFinset, ← heq, List.mem_toFinset]


/-! ### Step 2 of Lemma (lem:U): properties of the insertion -/

theorem getD_set_self_fu (P : OTab) (i : ℕ) (row : List ℕ) (hi : i < P.length) :
    (P.set i row).getD i [] = row := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne_fu (P : OTab) (i r : ℕ) (row : List ℕ) (h : r ≠ i) :
    (P.set i row).getD r [] = P.getD r [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem set_len_fu (P : OTab) (i : ℕ) (row : List ℕ) (h : row.length = (P.getD i []).length)
    (r : ℕ) : ((P.set i row).getD r []).length = (P.getD r []).length := by
  by_cases hr : r = i
  · subst hr
    by_cases hi : r < P.length
    · rw [getD_set_self_fu P r row hi, h]
    · rw [List.set_eq_of_length_le (by omega)]
  · rw [getD_set_ne_fu P i r row hr]

theorem appendAt_len_fu (P : OTab) (i x r : ℕ) :
    (P.getD r []).length ≤ ((appendAt P i x).getD r []).length := by
  unfold appendAt
  split_ifs with h
  · by_cases hr : r = i
    · subst hr
      rw [getD_set_self_fu P r _ h]; simp
    · rw [getD_set_ne_fu P i r _ hr]
  · by_cases hr : r < P.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
    · have : P.getD r [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this]; simp

theorem appendAt_zero_fu (P : OTab) (x : ℕ) :
    ((appendAt P 0 x).getD 0 []).length = (P.getD 0 []).length + 1 := by
  unfold appendAt
  split_ifs with h
  · rw [getD_set_self_fu P 0 _ h]; simp
  · have : P = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp

theorem wsAux_len_fu : ∀ (f : ℕ) (P : OTab) (x : ℕ) (mode : Bool) (i r : ℕ),
    (P.getD r []).length ≤ ((wsAux_fu f P x mode i).getD r []).length := by
  intro f
  induction f with
  | zero => intro P x mode i r; simp [wsAux_fu]
  | succ f ih =>
    intro P x mode i r
    cases mode with
    | false =>
      rw [wsAux_fu]
      split
      · exact appendAt_len_fu P i x r
      · split_ifs
        · exact le_trans (le_of_eq (set_len_fu P i _ (by simp) r).symm) (ih _ _ _ _ r)
        · exact le_trans (le_of_eq (set_len_fu P i _ (by simp) r).symm) (ih _ _ _ _ r)
    | true =>
      rw [wsAux_fu]
      split
      · exact le_trans (le_of_eq (set_len_fu P _ _ (by simp) r).symm) (ih _ _ _ _ r)
      · exact appendAt_len_fu P _ x r

theorem foldl_len_fu : ∀ (l : List ℕ) (P : OTab) (r : ℕ),
    (P.getD r []).length ≤ ((l.foldl wsInsert_fu P).getD r []).length := by
  intro l
  induction l with
  | nil => intro P r; simp
  | cons a l ih =>
    intro P r
    rw [List.foldl_cons]
    exact le_trans (wsAux_len_fu _ P a false 0 r) (ih _ r)

/-- Column insertion along the first row: the bumped entries move one step to the right and the
  last one is put at the end of the first row. -/
theorem chain_col_fu : ∀ (k f : ℕ) (P : OTab) (y c : ℕ),
    c + k = (P.getD 0 []).length → k < f → 1 ≤ c →
    (∀ t, c ≤ t → t + 1 < (P.getD 0 []).length →
      (P.getD 0 []).getD t 0 < (P.getD 0 []).getD (t + 1) 0) →
    (c < (P.getD 0 []).length → y < (P.getD 0 []).getD c 0) →
    (∀ r, 1 ≤ r → r ≤ (P.getD 0 []).length →
      (P.getD r []).length ≤ (P.getD 0 []).length - r) →
    ((wsAux_fu f P y true c).getD 0 []).length = (P.getD 0 []).length + 1 := by
  intro k
  induction k with
  | zero =>
    intro f P y c hc hf hc1 _ _ hstr
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [wsAux_fu]
    have hpred : ∀ r ∈ List.range (c + 1), ¬ (c - r < (P.getD r []).length) := by
      intro r hr
      rw [List.mem_range] at hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp only [Nat.sub_zero]; omega
      · have := hstr r hr0 (by omega)
        omega
    have hfind : (List.range (c + 1)).find? (fun r => decide (c - r < (P.getD r []).length ∧
        y < (P.getD r []).getD (c - r) 0)) = none := by
      rw [List.find?_eq_none]
      intro r hr
      have := hpred r hr
      simp only [decide_eq_true_eq, not_and]
      intro h; exact absurd h this
    have hfil : (List.range (c + 1)).filter
        (fun r => decide (c - r < (P.getD r []).length)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      have := hpred r hr
      simpa using this
    rw [hfind, hfil]
    exact appendAt_zero_fu P y
  | succ k ih =>
    intro f P y c hc hf hc1 hinc hy hstr
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hcL : c < (P.getD 0 []).length := by omega
    have hP0 : 0 < P.length := by
      by_contra h0
      have : P.getD 0 [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at hcL; simp at hcL
    rw [wsAux_fu]
    have hfind : (List.range (c + 1)).find? (fun r => decide (c - r < (P.getD r []).length ∧
        y < (P.getD r []).getD (c - r) 0)) = some 0 := by
      rw [List.range_succ_eq_map, List.find?_cons_of_pos]
      simp only [Nat.sub_zero, decide_eq_true_eq]
      exact ⟨hcL, hy hcL⟩
    rw [hfind]
    simp only [Nat.sub_zero]
    have hrow0 : (P.set 0 ((P.getD 0 []).set c y)).getD 0 [] = (P.getD 0 []).set c y :=
      getD_set_self_fu P 0 _ hP0
    have hrest : ∀ r, 1 ≤ r → (P.set 0 ((P.getD 0 []).set c y)).getD r [] = P.getD r [] :=
      fun r hr => getD_set_ne_fu P 0 r _ (by omega)
    have hget : ∀ t, t ≠ c → ((P.getD 0 []).set c y).getD t 0 = (P.getD 0 []).getD t 0 := by
      intro t ht
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ht)]
    have := ih f' (P.set 0 ((P.getD 0 []).set c y)) ((P.getD 0 []).getD c 0) (c + 1)
      (by rw [hrow0, List.length_set]; omega) (by omega) (by omega)
      (by
        intro t ht1 ht2
        rw [hrow0, List.length_set] at ht2
        rw [hrow0, hget t (by omega), hget (t + 1) (by omega)]
        exact hinc t (by omega) ht2)
      (by
        intro h
        rw [hrow0, List.length_set] at h
        rw [hrow0, hget (c + 1) (by omega)]
        exact hinc c le_rfl h)
      (by
        intro r hr1 hr2
        rw [hrow0, List.length_set] at hr2 ⊢
        rw [hrest r hr1]
        exact hstr r hr1 hr2)
    rw [this, hrow0, List.length_set]

/-- Inserting a letter smaller than all entries of the first row lengthens the first row. -/
theorem ws_min_fu (P : OTab) (x : ℕ) (hx : ∀ y ∈ P.getD 0 [], x < y)
    (hinc : ∀ t, t + 1 < (P.getD 0 []).length →
      (P.getD 0 []).getD t 0 < (P.getD 0 []).getD (t + 1) 0)
    (hstr : ∀ r, 1 ≤ r → r ≤ (P.getD 0 []).length →
      (P.getD r []).length ≤ (P.getD 0 []).length - r) :
    ((wsInsert_fu P x).getD 0 []).length = (P.getD 0 []).length + 1 := by
  by_cases hL : (P.getD 0 []).length = 0
  · have hnil : P.getD 0 [] = [] := List.length_eq_zero_iff.1 hL
    rw [ws_append_fu P x (by rw [hnil]; simp)]
    exact appendAt_zero_fu P x
  · obtain ⟨a, tl, hrow⟩ : ∃ a tl, P.getD 0 [] = a :: tl :=
      List.exists_cons_of_length_pos (by omega)
    have hP0 : 0 < P.length := by
      by_contra h0
      have : P.getD 0 [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at hL; simp at hL
    have hxa : x < a := hx a (by rw [hrow]; exact List.mem_cons_self)
    unfold wsInsert_fu
    rw [show P.length + (P.getD 0 []).length + 3 = (P.length + (P.getD 0 []).length + 2) + 1 from rfl,
      wsAux_fu]
    have hfi : (P.getD 0 []).findIdx? (fun y => decide (x < y)) = some 0 := by
      rw [hrow, List.findIdx?_cons]; simp [hxa]
    rw [hfi]
    simp only [if_true]
    have hrow0 : (P.set 0 ((P.getD 0 []).set 0 x)).getD 0 [] = (P.getD 0 []).set 0 x :=
      getD_set_self_fu P 0 _ hP0
    have hrest : ∀ r, 1 ≤ r → (P.set 0 ((P.getD 0 []).set 0 x)).getD r [] = P.getD r [] :=
      fun r hr => getD_set_ne_fu P 0 r _ (by omega)
    have hget : ∀ t, t ≠ 0 → ((P.getD 0 []).set 0 x).getD t 0 = (P.getD 0 []).getD t 0 := by
      intro t ht
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ht)]
    have := chain_col_fu ((P.getD 0 []).length - 1) (P.length + (P.getD 0 []).length + 2)
      (P.set 0 ((P.getD 0 []).set 0 x)) ((P.getD 0 []).getD 0 0) (0 + 1)
      (by rw [hrow0, List.length_set]; omega) (by omega) (by omega)
      (by
        intro t ht1 ht2
        rw [hrow0, List.length_set] at ht2
        rw [hrow0, hget t (by omega), hget (t + 1) (by omega)]
        exact hinc t ht2)
      (by
        intro h
        rw [hrow0, List.length_set] at h
        rw [hrow0, hget (0 + 1) (by omega)]
        exact hinc 0 h)
      (by
        intro r hr1 hr2
        rw [hrow0, List.length_set] at hr2 ⊢
        rw [hrest r hr1]
        exact hstr r hr1 hr2)
    rw [this, hrow0, List.length_set]

/-! ### Shifting all letters by a constant -/

/-- Add `m` to every entry. -/
def shiftT_fu (m : ℕ) (P : OTab) : OTab := P.map fun row => row.map (· + m)

theorem shift_getD_fu (m : ℕ) (P : OTab) (i : ℕ) :
    (shiftT_fu m P).getD i [] = (P.getD i []).map (· + m) := by
  simp only [shiftT_fu, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp

theorem findIdx_lt_fu (q : ℕ → Bool) : ∀ (l : List ℕ) (p : ℕ), l.findIdx? q = some p →
    p < l.length := by
  intro l
  induction l with
  | nil => intro p h; simp at h
  | cons a l ih =>
    intro p h
    rw [List.findIdx?_cons] at h
    split_ifs at h
    · simp at h; subst h; simp
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨q', hq', rfl⟩ := h
      have := ih q' hq'
      simp; omega

theorem findIdx_shift_fu (m x : ℕ) (row : List ℕ) :
    (row.map (· + m)).findIdx? (fun y => decide (x + m < y)) =
      row.findIdx? (fun y => decide (x < y)) := by
  induction row with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.findIdx?_cons, List.findIdx?_cons, ih]
    simp

theorem set_shift_fu (m : ℕ) (P : OTab) (i : ℕ) (row : List ℕ) :
    shiftT_fu m (P.set i row) = (shiftT_fu m P).set i (row.map (· + m)) := by
  unfold shiftT_fu; rw [List.map_set]

theorem appendAt_shift_fu (m : ℕ) (P : OTab) (i x : ℕ) :
    appendAt (shiftT_fu m P) i (x + m) = shiftT_fu m (appendAt P i x) := by
  unfold appendAt
  have hl : (shiftT_fu m P).length = P.length := by simp [shiftT_fu]
  rw [hl]
  split_ifs with h
  · rw [set_shift_fu, shift_getD_fu]; simp
  · simp [shiftT_fu]

theorem getD_shift_fu (m : ℕ) (row : List ℕ) (t : ℕ) (ht : t < row.length) :
    (row.map (· + m)).getD t 0 = row.getD t 0 + m := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem wsAux_shift_fu (m : ℕ) : ∀ (f : ℕ) (P : OTab) (x : ℕ) (mode : Bool) (i : ℕ),
    wsAux_fu f (shiftT_fu m P) (x + m) mode i = shiftT_fu m (wsAux_fu f P x mode i) := by
  intro f
  induction f with
  | zero => intro P x mode i; rw [wsAux_fu, wsAux_fu]
  | succ f ih =>
    intro P x mode i
    cases mode with
    | false =>
      rw [wsAux_fu, wsAux_fu, shift_getD_fu, findIdx_shift_fu]
      cases hfi : (P.getD i []).findIdx? (fun y => decide (x < y)) with
      | none =>
        dsimp only
        exact appendAt_shift_fu m P i x
      | some p =>
        have hp := findIdx_lt_fu _ _ _ hfi
        have hset : (shiftT_fu m P).set i (((P.getD i []).map (· + m)).set p (x + m)) =
            shiftT_fu m (P.set i ((P.getD i []).set p x)) := by
          rw [set_shift_fu, List.map_set]
        dsimp only
        rw [getD_shift_fu m _ p hp, hset]
        split_ifs
        · exact ih _ _ _ _
        · exact ih _ _ _ _
    | true =>
      rw [wsAux_fu, wsAux_fu]
      have hpred : (fun r => decide (i - r < ((shiftT_fu m P).getD r []).length ∧
          x + m < ((shiftT_fu m P).getD r []).getD (i - r) 0)) =
          (fun r => decide (i - r < (P.getD r []).length ∧ x < (P.getD r []).getD (i - r) 0)) := by
        funext r
        rw [shift_getD_fu, List.length_map]
        by_cases h : i - r < (P.getD r []).length
        · rw [getD_shift_fu m _ _ h]; simp [h]
        · simp only [h, false_and]
      have hfilt : (fun r => decide (i - r < ((shiftT_fu m P).getD r []).length)) =
          (fun r => decide (i - r < (P.getD r []).length)) := by
        funext r
        rw [shift_getD_fu, List.length_map]
      rw [hpred, hfilt]
      cases hfi : (List.range (i + 1)).find? (fun r => decide (i - r < (P.getD r []).length ∧
          x < (P.getD r []).getD (i - r) 0)) with
      | none =>
        dsimp only
        exact appendAt_shift_fu m P _ x
      | some r =>
        have hr := List.find?_some hfi
        simp only [decide_eq_true_eq] at hr
        have hset : (shiftT_fu m P).set r (((P.getD r []).map (· + m)).set (i - r) (x + m)) =
            shiftT_fu m (P.set r ((P.getD r []).set (i - r) x)) := by
          rw [set_shift_fu, List.map_set]
        dsimp only
        rw [shift_getD_fu, getD_shift_fu m _ _ hr.1, hset]
        exact ih _ _ _ _

theorem wsInsert_shift_fu (m : ℕ) (P : OTab) (x : ℕ) :
    wsInsert_fu (shiftT_fu m P) (x + m) = shiftT_fu m (wsInsert_fu P x) := by
  unfold wsInsert_fu
  have hl : (shiftT_fu m P).length = P.length := by simp [shiftT_fu]
  rw [hl, shift_getD_fu, List.length_map]
  exact wsAux_shift_fu m _ P x false 0

theorem foldl_shift_fu (m : ℕ) : ∀ (v : List ℕ) (P : OTab),
    (v.map (· + m)).foldl wsInsert_fu (shiftT_fu m P) = shiftT_fu m (v.foldl wsInsert_fu P) := by
  intro v
  induction v with
  | nil => intro P; rfl
  | cons a v ih =>
    intro P
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, wsInsert_shift_fu, ih]

theorem Pws_shift_fu (m : ℕ) (v : List ℕ) : Pws_fu (v.map (· + m)) = shiftT_fu m (Pws_fu v) :=
  foldl_shift_fu m v []

theorem readingWord_shift_fu (m : ℕ) (P : OTab) :
    readingWord (shiftT_fu m P) = (readingWord P).map (· + m) := by
  simp [readingWord, shiftT_fu, List.map_flatten, List.map_reverse]

theorem shift_inj_fu (m : ℕ) (P P' : OTab) (h : shiftT_fu m P = shiftT_fu m P') : P = P' := by
  have hinj : Function.Injective (fun row : List ℕ => row.map (· + m)) :=
    List.map_injective_iff.2 (add_left_injective m)
  exact List.map_injective_iff.2 hinj h

/-- **Lemma (lem:U)** for the Worley–Sagan insertion tableau of the reading word: Steps 1 and 2 of
  the note, by induction on `ℓ(μ)`. -/
theorem lemU_ws_fu : ∀ (ℓ : ℕ) (μ : SP), μ.len = ℓ → ∀ Q : OTab, IsSYTord μ.parts Q →
    Pws_fu (readingWord Q) = superstandard μ.parts → Q = superstandard μ.parts := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro μ hl Q hQ _
    have hp : μ.parts = [] := List.length_eq_zero_iff.1 hl
    have hQ0 : Q = [] := by
      have := hQ.1
      rw [hp] at this
      exact List.map_eq_nil_iff.1 this
    rw [hQ0, hp]
    rfl
  | succ ℓ ih =>
    intro μ hl Q hQ hP
    obtain ⟨m, tl, hμ⟩ : ∃ m tl, μ.parts = m :: tl :=
      List.exists_cons_of_length_pos (by have : μ.len = μ.parts.length := rfl; omega)
    obtain ⟨R, rest, rfl⟩ : ∃ R rest, Q = R :: rest := by
      have := hQ.1
      rw [hμ] at this
      cases Q with
      | nil => simp [shapeOf] at this
      | cons R rest => exact ⟨R, rest, rfl⟩
    have hR := first_row_fu μ m tl hμ R rest hQ hP
    subst hR
    obtain ⟨hshape, hperm, hrow, hcol⟩ := hQ
    have hm0 : 0 < m := μ.pos m (by rw [hμ]; exact List.mem_cons_self)
    have hstr := μ.strict
    rw [hμ, List.pairwise_cons] at hstr
    have hshr : shapeOf rest = tl := by
      rw [hμ] at hshape
      simp only [shapeOf, List.map_cons, List.cons.injEq] at hshape
      exact hshape.2
    let μ' : SP := ⟨tl, hstr.2, fun p hp => μ.pos p (by rw [hμ]; exact List.mem_cons_of_mem _ hp)⟩
    have hl' : μ'.len = ℓ := by
      have h1 : μ.len = μ.parts.length := rfl
      rw [hμ, List.length_cons] at h1
      show tl.length = ℓ
      omega
    rw [readingWord_cons_fu] at hperm hP
    have hpermA : (readingWord rest).Perm (List.range' (1 + m) tl.sum) := by
      rw [hμ, List.sum_cons, ← List.range'_append_1] at hperm
      have h2 : (readingWord rest ++ List.range' 1 m).Perm
          (List.range' (1 + m) tl.sum ++ List.range' 1 m) := hperm.trans List.perm_append_comm
      exact (List.perm_append_right_iff _).1 h2
    have hAge : ∀ x ∈ readingWord rest, m + 1 ≤ x := by
      intro x hx
      have := hpermA.mem_iff.1 hx
      rw [List.mem_range'_1] at this
      omega
    have hent : ∀ row ∈ rest, ∀ x ∈ row, m + 1 ≤ x := fun row hrow x hx =>
      hAge x ((mem_readingWord_fu rest x).2 ⟨row, hrow, hx⟩)
    set Q' : OTab := rest.map (fun row => row.map (· - m)) with hQ'def
    have hrestQ : rest = shiftT_fu m Q' := by
      rw [hQ'def]
      unfold shiftT_fu
      rw [List.map_map]
      conv_lhs => rw [← List.map_id rest]
      apply List.map_congr_left
      intro row hrow
      simp only [Function.comp_apply, List.map_map, id]
      conv_lhs => rw [← List.map_id row]
      apply List.map_congr_left
      intro x hx
      have := hent row hrow x hx
      simp only [Function.comp_apply, id]
      omega
    have hrwQ' : readingWord Q' = (readingWord rest).map (· - m) := by
      simp [hQ'def, readingWord, List.map_flatten, List.map_reverse]
    have hQ'row : ∀ i, Q'.getD i [] = (rest.getD i []).map (· - m) := by
      intro i
      simp only [hQ'def, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rest[i]? <;> simp
    have hgetD : ∀ (row : List ℕ) t, (row.map (· - m)).getD t 0 = row.getD t 0 - m := by
      intro row t
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases row[t]? <;> simp
    have hrealr : ∀ i t, t < (rest.getD i []).length → m + 1 ≤ (rest.getD i []).getD t 0 := by
      intro i t ht
      have hi : i < rest.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht
        simp at ht
      exact hent _ (PhiElem.getD_mem rest [] i hi) _ (PhiElem.getD_mem _ 0 t ht)
    have hQ' : IsSYTord μ'.parts Q' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show shapeOf Q' = tl
        rw [← hshr]
        simp [hQ'def, shapeOf, Function.comp_def]
      · show (readingWord Q').Perm (List.range' 1 tl.sum)
        rw [hrwQ']
        have h1 := hpermA.map (· - m)
        have h2 : (List.range' (1 + m) tl.sum).map (· - m) = List.range' 1 tl.sum := by
          rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          omega
        rw [h2] at h1
        exact h1
      · intro i t ht
        rw [hQ'row, List.length_map] at ht
        rw [hQ'row, hgetD, hgetD]
        have h1 := hrow (i + 1) t (by rw [List.getD_cons_succ]; exact ht)
        rw [List.getD_cons_succ] at h1
        have h2 := hrealr i t (by omega)
        omega
      · intro i t ht
        rw [hQ'row, List.length_map] at ht
        rw [hQ'row, hQ'row, hgetD, hgetD]
        have h1 := hcol (i + 1) t (by rw [List.getD_cons_succ]; exact ht)
        rw [List.getD_cons_succ, List.getD_cons_succ] at h1
        have h2 := hrealr (i + 1) t ht
        omega
    have hpermQ' : (readingWord Q').Perm (List.range' 1 (readingWord Q').length) := by
      have := hQ'.2.1
      rw [this.length_eq, List.length_range']
      exact this
    obtain ⟨ν, hν⟩ := sagan_worley_Pws_std_cited (readingWord Q') hpermQ'
    set P' := Pws_fu (readingWord Q') with hP'def
    obtain ⟨hνs, hνp, hνr, hνc⟩ := hν
    have hPA : Pws_fu (readingWord rest) = shiftT_fu m P' := by
      rw [hrestQ, readingWord_shift_fu, Pws_shift_fu]
    have hfold : (List.range' 1 m).foldl wsInsert_fu (shiftT_fu m P') = superstandard μ.parts := by
      rw [← hP]
      unfold Pws_fu
      rw [List.foldl_append]
      congr 1
      exact hPA.symm
    have hlenP : ∀ a, (P'.getD a []).length = ν.part a := len_getD_fu P' ν.parts hνs
    have hshrow : ∀ a, (shiftT_fu m P').getD a [] = (P'.getD a []).map (· + m) :=
      shift_getD_fu m P'
    have hP'pos : ∀ a t, t < (P'.getD a []).length → 1 ≤ (P'.getD a []).getD t 0 := by
      intro a t ht
      have ha : a < P'.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht
        simp at ht
      have hmem : (P'.getD a []).getD t 0 ∈ P'.flatten :=
        List.mem_flatten.2 ⟨_, PhiElem.getD_mem P' [] a ha, PhiElem.getD_mem _ 0 t ht⟩
      have := hνp.mem_iff.1 hmem
      rw [List.mem_range'_1] at this
      omega
    -- the first row of `P'` is shorter than `m`
    have hν1 : ν.part 0 < m := by
      have hr : List.range' 1 m = 1 :: List.range' 2 (m - 1) := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [List.range'_succ]
        rfl
      have h1 := ws_min_fu (shiftT_fu m P') 1
        (by
          intro y hy
          rw [hshrow] at hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
          have := hP'pos 0 t ht
          rw [List.getD_eq_getElem _ _ ht] at this
          omega)
        (by
          intro t ht
          rw [hshrow, List.length_map] at ht
          rw [hshrow, getD_shift_fu m _ t (by omega), getD_shift_fu m _ (t + 1) ht]
          have := hνr 0 t ht
          omega)
        (by
          intro r hr1 hr2
          rw [hshrow 0, List.length_map, hlenP] at hr2 ⊢
          rw [hshrow r, List.length_map, hlenP]
          by_cases hrl : r < ν.parts.length
          · have := PhiElem.part_gap ν (k := 0) (i := r) (Nat.zero_le _) hrl
            omega
          · have : ν.part r = 0 := by
              simp only [SP.part, List.getD_eq_getElem?_getD]
              rw [List.getElem?_eq_none (by omega)]; rfl
            omega)
      have h2 := foldl_len_fu (List.range' 2 (m - 1)) (wsInsert_fu (shiftT_fu m P') 1) 0
      rw [hr, List.foldl_cons] at hfold
      rw [hfold, hμ, ss_cons_fu, h1, hshrow, List.length_map, hlenP] at h2
      simp only [List.getD_cons_zero, List.length_range'] at h2
      omega
    have hνgt : ∀ p ∈ ν.parts, m > p := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have h1 := part_anti_fu ν (Nat.zero_le i)
      have h2 : ν.part i = ν.parts[i] := by
        simp [SP.part, List.getD_eq_getElem?_getD, hi]
      omega
    let μs : SP := ⟨m :: ν.parts, List.pairwise_cons.2 ⟨hνgt, ν.strict⟩, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | h
      · exact hm0
      · exact ν.pos p h⟩
    have hTs : IsStdShifted_ev μs.parts (List.range' 1 m :: shiftT_fu m P') := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show shapeOf (List.range' 1 m :: shiftT_fu m P') = m :: ν.parts
        rw [← hνs]
        simp [shapeOf, shiftT_fu, Function.comp_def]
      · show (List.range' 1 m :: shiftT_fu m P').flatten.Perm (List.range' 1 (m :: ν.parts).sum)
        rw [List.flatten_cons, List.sum_cons, ← List.range'_append_1]
        apply List.Perm.append_left
        have h1 : (shiftT_fu m P').flatten = P'.flatten.map (· + m) := by
          simp [shiftT_fu, List.map_flatten]
        rw [h1]
        have h2 := hνp.map (· + m)
        have h3 : (List.range' 1 ν.parts.sum).map (· + m) = List.range' (1 + m) ν.parts.sum := by
          rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          omega
        rw [h3] at h2
        exact h2
      · intro i t ht
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, List.length_range'] at ht ⊢
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_range', List.getElem_range']
          omega
        | succ i =>
          rw [List.getD_cons_succ, hshrow, List.length_map] at ht
          rw [List.getD_cons_succ, hshrow, getD_shift_fu m _ t (by omega),
            getD_shift_fu m _ (t + 1) ht]
          have := hνr i t ht
          omega
      · intro i t ht
        cases i with
        | zero =>
          rw [List.getD_cons_succ, hshrow, List.length_map] at ht
          rw [List.getD_cons_succ, List.getD_cons_zero, hshrow, getD_shift_fu m _ t ht]
          have h1 := hP'pos 0 t ht
          have h2 : (List.range' 1 m).getD (t + 1) 0 ≤ m := by
            by_cases h : t + 1 < m
            · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range']
              omega
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
              simp
          omega
        | succ i =>
          rw [List.getD_cons_succ, hshrow, List.length_map] at ht
          rw [List.getD_cons_succ, List.getD_cons_succ, hshrow, hshrow, getD_shift_fu m _ t ht]
          have h1 := hνc i t ht
          by_cases h : t + 1 < (P'.getD i []).length
          · rw [getD_shift_fu m _ (t + 1) h]
            omega
          · have h0 : ((P'.getD i []).map (· + m)).getD (t + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega)]
              rfl
            rw [h0]
            have := hP'pos (i + 1) t ht
            omega
    have hCB := haiman_Pws_reading_cited μs _ hTs
    have hCB' : Pws_fu (readingWord P') = P' :=
      haiman_Pws_reading_cited ν P' ⟨hνs, hνp, hνr, hνc⟩
    have hTeq : List.range' 1 m :: shiftT_fu m P' = superstandard μ.parts := by
      rw [← hCB, readingWord_cons_fu, readingWord_shift_fu]
      unfold Pws_fu
      rw [List.foldl_append]
      have h1 : (List.map (· + m) (readingWord P')).foldl wsInsert_fu [] = shiftT_fu m P' := by
        have h2 := Pws_shift_fu m (readingWord P')
        rw [hCB'] at h2
        exact h2
      rw [h1]
      exact hfold
    rw [hμ, ss_cons_fu] at hTeq
    have hPss : P' = superstandard tl :=
      shift_inj_fu m _ _ (List.cons.inj hTeq).2
    have hQ'eq : Q' = superstandard tl := ih μ' hl' Q' hQ' hPss
    rw [hμ, ss_cons_fu, hrestQ, hQ'eq]
    rfl

/-- **Lemma (lem:U).** From Steps 1–2 of the note for Worley–Sagan insertion (`lemU_ws_fu`) and
  Haiman's Cor. 6.3 (`haiman_rect_Pws_cited`). -/
theorem lem_U (μ : SP) (Q : OTab) (hQ : IsSYTord μ.parts Q)
    (hr : rectOrd Q = superstandard μ.parts) : Q = superstandard μ.parts := by
  apply lemU_ws_fu μ.len μ rfl Q hQ
  rw [← haiman_rect_Pws_cited μ.parts (μ.strict.imp fun h => le_of_lt h) μ.pos Q hQ, hr]
  apply List.filter_eq_self.2
  intro row hrow
  have hlen : row.length ∈ shapeOf (superstandard μ.parts) := List.mem_map.2 ⟨row, hrow, rfl⟩
  rw [shape_superstandard_eb] at hlen
  have := μ.pos _ hlen
  simp only [ne_eq, decide_eq_true_eq]
  intro h0
  rw [h0] at this
  simp at this

/-! ### Proposition (prop:phiimage), conclusion -/

/-- `Q_RSK(u) = U^o_μ` if `P_RSK(u)` has shape `μ` and `Q_mix(u) = U_μ` (Lemma (lem:U) with
  Haiman's theorem). -/
theorem Qrsk_eq_super_fu (μ : SP) (u : List ℕ) (hsh : shapeOf (Prsk u) = μ.parts)
    (hQ : Qmix u = superstandard μ.parts) : Qrsk u = superstandard μ.parts := by
  have hsyt := schensted_Qrsk_syt_cited u
  rw [hsh] at hsyt
  apply lem_U μ (Qrsk u) hsyt
  have hperm : (standardize u).Perm (List.range' 1 (standardize u).length) := by
    rw [standardize_length_eb]; exact standardize_perm_eb u
  have c6 := haiman_Qmix_rect_cited (standardize u) hperm
  have hst : Qmix (standardize u) = Qmix u := by
    unfold Qmix; rw [standardize_of_perm_eb _ hperm]
  rw [schensted_Qrsk_standardize_cited, hst, hQ] at c6
  have hlen : (rectOrd (Qrsk u)).length = (superstandard μ.parts).length := by
    rw [rectOrd_length_fu]
    have h1 : (Qrsk u).length = (shapeOf (Qrsk u)).length := by simp [shapeOf]
    have h2 : (superstandard μ.parts).length = (shapeOf (superstandard μ.parts)).length := by
      simp [shapeOf]
    rw [h1, h2, hsyt.1, shape_superstandard_eb]
  rw [← c6] at hlen ⊢
  exact (List.Sublist.eq_of_length List.filter_sublist hlen.symm).symm

/-- **Proposition (prop:phiimage).** Derived from `prop_typeA`, `prop_complement`, `lem_Q`
  (via `lem_inC1`), `lem_U` and the cited facts above. -/
theorem prop_phiimage (la μ : SP) (h : μ.Subset la) (T : STab) (hT : InSOOT la μ.parts T) :
    (Unprimed T → ((∃ F ∈ EB la μ, Phi F = T) ↔
      ValidShifted (evacA la.len (absRows T)) ∧
        ∃ F ∈ EB la μ, arrayRows F = evacA la.len (absRows T))) ∧
    (∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) → Pmix u = T → Qmix u = superstandard μ.parts →
      ((∃ F ∈ EB la μ, Phi F = T) ↔
        shapeOf (Prsk u) = μ.parts ∧ ∃ F ∈ EB la μ, arrayRows F = evacA la.len (Prsk u))) := by
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  constructor
  · intro hU
    have hY := isUnprimedTab_absRows_fu la μ T hT hU
    have cY := schutzenberger_evacA_invol_fu la.len _ (ssyt_of_unprimedTab_fu _ μ _ hY)
    constructor
    · rintro ⟨F, hF, hΦ⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have cX := schutzenberger_evacA_invol_fu la.len _ (ssyt_of_unprimedTab_fu _ μ _ hX)
      have tA := prop_typeA la.len μ (arrayRows F) hX
      have hU' : Unprimed (PhiRows la.len (arrayRows F)) := by
        have : PhiRows la.len (arrayRows F) = T := hΦ
        rw [this]; exact hU
      have habs : absRows T = evacA la.len (arrayRows F) := by
        rw [← (tA.2 hU').1]
        have : PhiRows la.len (arrayRows F) = T := hΦ
        rw [this]
      rw [habs, cX.1]
      exact ⟨validShifted_of_unprimedTab_fu _ μ _ hX, F, hF, rfl⟩
    · rintro ⟨-, F, hF, hXe⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have tA := prop_typeA la.len μ (arrayRows F) hX
      have hev : evacA la.len (arrayRows F) = absRows T := by rw [hXe]; exact cY.1
      have hU' : Unprimed (PhiRows la.len (arrayRows F)) :=
        tA.1.2 (by rw [hev]; exact validShifted_of_unprimedTab_fu _ μ _ hY)
      refine ⟨F, hF, ?_⟩
      show PhiRows la.len (arrayRows F) = T
      rw [← unprimed_eq_fu _ hU', ← unprimed_eq_fu T hU, (tA.2 hU').1, hev]
  · intro u hu hP hQ
    constructor
    · rintro ⟨F, hF, hΦ⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have cX := schutzenberger_evacA_invol_fu la.len _ (ssyt_of_unprimedTab_fu _ μ _ hX)
      have huw : u = revComp la.len (readingWord (arrayRows F)) :=
        (prop_complement la μ h T hT).1 u _ hu (revComp_mem_fu _ _ hX.2.1) hP hQ hΦ
          (Qmix_revComp_fu _ μ _ hX)
      have hPr : Prsk u = evacA la.len (arrayRows F) := by rw [huw]; rfl
      rw [hPr, cX.2, cX.1]
      exact ⟨hX.1, F, hF, rfl⟩
    · rintro ⟨hsh, F, hF, hXe⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have cU := schutzenberger_evacA_invol_fu la.len _ (schensted_Prsk_ssyt_fu la.len u hu)
      have hPw : Prsk (revComp la.len (readingWord (arrayRows F))) = Prsk u := by
        show evacA la.len (arrayRows F) = Prsk u
        rw [hXe]; exact cU.1
      have hQu := Qrsk_eq_super_fu μ u hsh hQ
      have hQw := Qrsk_eq_super_fu μ _ (by rw [hPw]; exact hsh) (Qmix_revComp_fu _ μ _ hX)
      have huw := knuth_rsk_inj_cited u _ hPw.symm (by rw [hQu, hQw])
      refine ⟨F, hF, ?_⟩
      show Pmix (revComp la.len (readingWord (arrayRows F))) = T
      rw [← huw]; exact hP

end ShiftedOOF

#print axioms ShiftedOOF.prop_bounds_a
#print axioms ShiftedOOF.typeD_a_fu
#print axioms ShiftedOOF.typeD_b_fu
#print axioms ShiftedOOF.prop_typeD
#print axioms ShiftedOOF.prop_phiimage
#print axioms ShiftedOOF.bounds_b_second_fu
#print axioms ShiftedOOF.prop_bounds_b
#print axioms ShiftedOOF.prop_REB
#print axioms ShiftedOOF.thm_caneq
#print axioms ShiftedOOF.lemU_ws_fu
#print axioms ShiftedOOF.lem_U
