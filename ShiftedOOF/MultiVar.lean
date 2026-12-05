import ShiftedOOF.Ivanov
import ShiftedOOF.HookRows

set_option linter.style.header false

/-!
# Multivariate version: Proposition 2 (`z`-hooks) and Theorem B

`claims_AB.tex`, §4. Everything lives in the field `ℚ(z_0, z_1, …)`.
-/

namespace ShiftedOOF

open Finset MvPolynomial

/-- The field `ℚ(z_0, z_1, …)`. -/
abbrev ZField := FractionRing (MvPolynomial ℕ ℚ)

/-- The variable `z_c`. -/
noncomputable def z (c : ℕ) : ZField := algebraMap _ _ (X c : MvPolynomial ℕ ℚ)

/-- `a_k = z_0 + ⋯ + z_{k-2}`, i.e. `a_1 = 0` and `a_{c+2} - a_{c+1} = z_c`. -/
noncomputable def az (k : ℕ) : ZField := ∑ c ∈ range (k - 1), z c

/-- `z(S) = ∑_{v ∈ S} z_{c(v)}` for a set of cells `(row, content)`. -/
noncomputable def zS (S : Finset (ℕ × ℕ)) : ZField := ∑ v ∈ S, z v.2

/-- `z[p, q-1] = z_p + ⋯ + z_{q-1}` (`0` if `q ≤ p`). -/
noncomputable def zI (p q : ℕ) : ZField := ∑ c ∈ Ico p q, z c

theorem zS_eq (S : Finset (ℕ × ℕ)) : zS S = ((S.val.map (fun v => v.2)).map z).sum := by
  rw [Multiset.map_map]
  rfl

theorem az_succ (P : ℕ) : az (P + 1) = ∑ c ∈ range P, z c := by
  simp [az]

theorem zI_eq_sub {p q : ℕ} (h : p ≤ q) : zI p q = az (q + 1) - az (p + 1) := by
  rw [zI, az_succ, az_succ, Finset.sum_Ico_eq_sub _ h]

theorem zI_ne_zero {p q : ℕ} (h : p < q) : zI p q ≠ 0 := by
  have hz : zI p q = algebraMap (MvPolynomial ℕ ℚ) ZField (∑ c ∈ Ico p q, X c) := by
    simp [zI, z, map_sum]
  rw [hz]
  intro h0
  have h1 : (∑ c ∈ Ico p q, X c : MvPolynomial ℕ ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) ZField
    rw [h0, map_zero]
  have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
  simp only [map_sum, MvPolynomial.eval_X, sum_const, Nat.card_Ico, map_zero, nsmul_eq_mul,
    mul_one, Nat.cast_eq_zero] at h2
  omega

open Classical in
/-- **Proposition 2 (prop:hooks).** `H_a(λ) = ∏_{u ∈ λ} z(H_u)`. -/
theorem prop_hooks (la : SP) : Ha la az = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  -- the right side, row by row
  have hrhs : ∏ u ∈ SP.cells la, zS (SP.hookCells la u) =
      ∏ i ∈ range la.len, ∏ t ∈ range (la.part i), zS (SP.hookCells la (i, t)) := by
    unfold SP.cells
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext t
    have := la.part_le_sub_hr (Nat.zero_le i) (mem_range.mp hi)
    simp only [mem_filter, mem_range]
    omega
  rw [hrhs, Ha, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← Finset.prod_filter_mul_prod_filter_not (range (la.part i))
    (fun t => la.len ≤ i + 1 + t)]
  -- unbent hooks: `z(H_u) = a_{λ_i+1} - a_{λ_i-h+1}`, `h` over `unbentLens`
  have hunb : ∏ t ∈ (range (la.part i)).filter (fun t => la.len ≤ i + 1 + t),
      zS (SP.hookCells la (i, t)) =
      ∏ h ∈ la.unbentLens i, (az (la.part i + 1) - az (la.part i - h + 1)) := by
    rw [← la.image_hookLenU hi, Finset.prod_image (la.hookLenU_injOn i)]
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [SP.unbentDom, mem_filter, mem_range] at ht
    rw [zS_eq, la.hook_contents_unbent hi ht.1 ht.2, la.hook_card_unbent hi ht.1 ht.2]
    have hle : la.part i - la.hookLenU i t ≤ la.part i := Nat.sub_le _ _
    rw [show ((Ico (la.part i - la.hookLenU i t) (la.part i)).val.map z).sum =
      zI (la.part i - la.hookLenU i t) (la.part i) from rfl, zI_eq_sub hle]
  -- bent hooks: `z(H_u) = a_{λ_i+1} + a_{λ_j+1}`, `j > i`
  have hbent : ∏ t ∈ (range (la.part i)).filter (fun t => ¬ la.len ≤ i + 1 + t),
      zS (SP.hookCells la (i, t)) =
      ∏ j ∈ Ioo i la.len, (az (la.part i + 1) + az (la.part j + 1)) := by
    have hpi := la.part_le_sub_hr (i := i) (j := la.len - 1) (by omega) (by omega)
    have hp1 := la.part_pos_hr (k := la.len - 1) (by omega)
    refine Finset.prod_nbij' (fun t => i + 1 + t) (fun j => j - i - 1) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_range, mem_Ioo] at ht ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range, mem_Ioo] at hj ⊢
      omega
    · intro t ht
      omega
    · intro j hj
      simp only [mem_Ioo] at hj
      omega
    · intro t ht
      simp only [mem_filter, mem_range, not_le] at ht
      rw [zS_eq, la.hook_contents_bent ht.1 ht.2, Multiset.map_add, Multiset.sum_add,
        az_succ, az_succ]
      rfl
  -- the factorial power, with the factors `s = λ_k + 1` split off
  have hfac : facPow (az (la.part i + 1)) az (la.part i) =
      (∏ h ∈ la.unbentLens i, (az (la.part i + 1) - az (la.part i - h + 1))) *
        ∏ k ∈ Ioo i la.len, (az (la.part i + 1) - az (la.part k + 1)) := by
    have hrefl : facPow (az (la.part i + 1)) az (la.part i) =
        ∏ h ∈ Icc 1 (la.part i), (az (la.part i + 1) - az (la.part i - h + 1)) := by
      unfold facPow
      refine Finset.prod_nbij' (fun s => la.part i - s) (fun h => la.part i - h) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [mem_range, mem_Icc] at hs ⊢
        omega
      · intro h hh
        simp only [mem_range, mem_Icc] at hh ⊢
        omega
      · intro s hs
        simp only [mem_range] at hs
        omega
      · intro h hh
        simp only [mem_Icc] at hh
        omega
      · intro s hs
        simp only [mem_range] at hs
        rw [show la.part i - (la.part i - s) = s by omega]
    rw [hrefl, ← Finset.prod_filter_mul_prod_filter_not (Icc 1 (la.part i))
      (fun h => ∀ k, i < k → k < la.len → h ≠ la.part i - la.part k)]
    congr 1
    rw [la.unbentLens_compl i, Finset.prod_image (la.sub_part_injOn i)]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [mem_Ioo] at hk
    have := la.part_lt_hr hk.1 hk.2
    rw [Nat.sub_sub_self this.le]
  have hj : (∏ j ∈ range la.len, if i < j then
      (az (la.part i + 1) + az (la.part j + 1)) / (az (la.part i + 1) - az (la.part j + 1))
      else 1) =
      ∏ j ∈ Ioo i la.len,
        (az (la.part i + 1) + az (la.part j + 1)) / (az (la.part i + 1) - az (la.part j + 1)) := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  rw [hfac, hj, hunb, hbent, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [mem_Ioo] at hk
  have hlt := la.part_lt_hr hk.1 hk.2
  have hne : az (la.part i + 1) - az (la.part k + 1) ≠ 0 := by
    rw [← zI_eq_sub hlt.le]
    exact zI_ne_zero hlt
  field_simp

/-- The left side of Theorem B: `∑_{T ∈ SYT(λ/μ)} ∏_{k=1}^{N-m} 1 / z(T^{-1}[≥ k])`
  (labels are `0`-based here, so `T^{-1}[≥ k]` becomes `{u : T u ≥ k}`, `k = 0, …, N-m-1`). -/
noncomputable def lhsB (la μ : SP) : ZField :=
  ∑ T ∈ SP.SYT la μ, ∏ k ∈ range (SP.skewCells la μ).card,
    (∑ u : SP.skewCells la μ, if k ≤ (T u).val then z u.1.2 else 0)⁻¹

/-- The numerator on the right of Theorem B:
  `∑_{T ∈ SOOT} ∏_{unprimed} z[c, λ_r - 1] ∏_{primed} (z[0, λ_r - 1] + z[0, c - 1])`. -/
noncomputable def numB (la μ : SP) : ZField :=
  ∑ T ∈ SP.SOOTL la μ.parts, ∏ u,
    if T.pr u then zI 0 (la.toStrictPart.lam (T.r u)) + zI 0 (content u)
    else zI (content u) (la.toStrictPart.lam (T.r u))

/-- **Theorem B (thm:B).** Multivariate shifted Okounkov–Olshanski formula.
  Proof in the note: `ivanov_pieri` + `ivanov_vanish` + `ivanov_diag` by induction,
  then `ppoly_symm`, `eq_tab`, `row_lemma` and `prop_hooks`. -/
theorem theorem_B (la μ : SP) (h : μ.Subset la) :
    lhsB la μ = numB la μ / ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  sorry

/-- Every factor of the numerator of Theorem B is a nonzero sum of `z`'s (the reason the
  sum runs over `SOOT`). Stated as: no factor is `0`. -/
theorem numB_factor_ne_zero (la μ : SP) (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL la μ.parts) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (if T.pr u then zI 0 (la.toStrictPart.lam (T.r u)) + zI 0 (content u)
      else zI (content u) (la.toStrictPart.lam (T.r u))) ≠ 0 := by
  sorry

end ShiftedOOF
