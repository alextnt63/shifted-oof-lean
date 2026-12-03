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

/-- **Proposition (prop:bounds)(a).** Universal two-sided bounds. -/
theorem prop_bounds_a (la μ : SP) (h : μ.Subset la) :
    (SP.g la SP.empty : ℚ) / la.size.descFactorial μ.size * SP.sootCard la μ ≤ SP.g la μ ∧
      (SP.g la μ : ℚ) ≤ (SP.g la SP.empty : ℚ) / la.size.descFactorial μ.size * SP.sootCard la μ *
        (∏ i ∈ range μ.len, (la.part i : ℚ)) *
        ∏ u ∈ (SP.cells μ).filter (fun u => 0 < u.2), ((la.part 0 : ℚ) + u.2) := by
  sorry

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
