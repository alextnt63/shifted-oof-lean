import ShiftedOOF.Ivanov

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

/-- **Proposition 2 (prop:hooks).** `H_a(λ) = ∏_{u ∈ λ} z(H_u)`. -/
theorem prop_hooks (la : SP) : Ha la az = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  sorry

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
