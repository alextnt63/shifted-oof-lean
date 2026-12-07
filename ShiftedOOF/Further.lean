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

/-- **Proposition (prop:bounds)(b).** Staircase asymptotics. -/
theorem prop_bounds_b (μ : SP) (hμ : 0 < μ.len) :
    Tendsto (fun m : ℕ => (SP.g (SP.staircase m) μ : ℝ) / SP.g (SP.staircase m) SP.empty) atTop
        (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) ∧
      Tendsto (fun m : ℕ => (SP.sootCard (SP.staircase m) μ : ℝ) / (m : ℝ) ^ μ.size) atTop
        (𝓝 (2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℝ) / μ.size.factorial)) := by
  sorry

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

/-- **Lemma (lem:U).** -/
theorem lem_U (μ : SP) (Q : OTab) (hQ : IsSYTord μ.parts Q)
    (hr : rectOrd Q = superstandard μ.parts) : Q = superstandard μ.parts := by
  sorry

/-! Proposition (prop:phiimage) is proved at the end of the file (it uses `cd_le_iff_fu`). -/

/-! ## 2. When is `|E^B| = |SOOT^can|`? -/

open Classical in
/-- `|SOOT(λ/μ)^can|`. -/
noncomputable def sootCanCard (la μ : SP) : ℕ :=
  ((SP.SOOTL la μ.parts).filter fun T => IsCanonical (ofFilling μ.parts T)).card

/-- **Theorem (thm:caneq).** -/
theorem thm_caneq (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (EB la μ).card = sootCanCard la μ ↔
      (μ.len = 1 ∧ μ.part 0 ≤ la.part (la.len - 1)) ∨
        (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
  sorry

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

open Classical in
/-- **Proposition (prop:REB).** `R` is a bijection onto the admissible diagrams, and the weights
  are arm weights; the sum is the numerator of Theorem B. -/
theorem prop_REB (la μ : SP) (h : μ.Subset la) :
    Set.BijOn (RT (la := la) (μ := μ)) ↑(SP.SOOTL la μ.parts) {D | Admissible la μ D} ∧
      numB la μ = ∑ D ∈ (doubled la).powerset.filter (Admissible la μ), ∏ v ∈ D, zArm la v := by
  sorry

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
  the same definition. **Cited** (Schützenberger; see Sagan, *The Symmetric Group*, Ch. 3, as used in Remark
  (rem:gap) of the note; Fulton, *Young Tableaux*, App. A.1). For a semistandard `Y` with entries
  in `[n]`: `P_RSK(w(Y)) = Y`, `P_RSK(w̄) = evac(P_RSK(w))`, evacuation is a shape-preserving
  involution. With `evacA n Y = P_RSK(w̄(Y))` this reads as follows. -/
theorem schutzenberger_evacA_invol_cited (n : ℕ) (Y : OTab) (hY : IsSSYT_fu n Y) :
    evacA n (evacA n Y) = Y ∧ shapeOf (evacA n Y) = shapeOf Y :=
  schutzenberger_evacA_involution_cited n Y hY

/-- Alias of `schensted_Prsk_semistandard_cited` (Phi.lean). **Cited** (Schensted 1961; Sagan,
  *The Symmetric Group*, Thm 3.1.1 and §3.4): the insertion
  tableau of a word over `[n]` is semistandard with entries in `[n]`. -/
theorem schensted_Prsk_ssyt_cited (n : ℕ) (u : List ℕ) (hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) :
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
    have cY := schutzenberger_evacA_invol_cited la.len _ (ssyt_of_unprimedTab_fu _ μ _ hY)
    constructor
    · rintro ⟨F, hF, hΦ⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have cX := schutzenberger_evacA_invol_cited la.len _ (ssyt_of_unprimedTab_fu _ μ _ hX)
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
      have cX := schutzenberger_evacA_invol_cited la.len _ (ssyt_of_unprimedTab_fu _ μ _ hX)
      have huw : u = revComp la.len (readingWord (arrayRows F)) :=
        (prop_complement la μ h T hT).1 u _ hu (revComp_mem_fu _ _ hX.2.1) hP hQ hΦ
          (Qmix_revComp_fu _ μ _ hX)
      have hPr : Prsk u = evacA la.len (arrayRows F) := by rw [huw]; rfl
      rw [hPr, cX.2, cX.1]
      exact ⟨hX.1, F, hF, rfl⟩
    · rintro ⟨hsh, F, hF, hXe⟩
      have hX := isUnprimedTab_arrayRows_fu la μ F (hB F hF)
      have cU := schutzenberger_evacA_invol_cited la.len _ (schensted_Prsk_ssyt_cited la.len u hu)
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
