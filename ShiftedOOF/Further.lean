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

/-- **Proposition (prop:phiimage).** -/
theorem prop_phiimage (la μ : SP) (h : μ.Subset la) (T : STab) (hT : InSOOT la μ.parts T) :
    (Unprimed T → ((∃ F ∈ EB la μ, Phi F = T) ↔
      ValidShifted (evacA la.len (absRows T)) ∧
        ∃ F ∈ EB la μ, arrayRows F = evacA la.len (absRows T))) ∧
    (∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) → Pmix u = T → Qmix u = superstandard μ.parts →
      ((∃ F ∈ EB la μ, Phi F = T) ↔
        shapeOf (Prsk u) = μ.parts ∧ ∃ F ∈ EB la μ, arrayRows F = evacA la.len (Prsk u))) := by
  sorry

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

/-- **Proposition (prop:typeD).** -/
theorem prop_typeD (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    ((SOOTQ la μ).card = 2 ^ μ.len * SP.sootCard la μ ∧
      ∑ T ∈ SOOTQ la μ, ∏ u, factor la.toStrictPart.lam T u =
        2 ^ μ.len * ∑ T ∈ SP.SOOTL la μ.parts, ∏ u, factor la.toStrictPart.lam T u) ∧
    ((ED la μ).card = (EB la μ).card ↔
      μ.len = la.len ∨ la.part μ.len < μ.part (μ.len - 1)) ∧
    ((ED la μ).card = SP.sootCard la μ ↔
      μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
  sorry

end ShiftedOOF

#print axioms ShiftedOOF.prop_bounds_a
