import ShiftedOOF.ClosedFormula

set_option linter.style.header false

/-!
# Staircases: Schröder numbers, polynomiality, vanishing

Proposition 18 (Schröder), Theorem 19 (staircases are polynomial), the explicit
polynomials, Proposition 20 (vanishing one step below the range).
-/

namespace ShiftedOOF

open Finset Polynomial

/-- `S(p,q → n,k)`: number of `E/N/D` lattice paths from `(p,q)` to `(n,k)` weakly below
  `y = x` (`0` if `q > p`). Defined by the first-step decomposition of such paths. -/
def schr (n k : ℕ) (p q : ℕ) : ℕ :=
  if h₁ : q > p ∨ p > n ∨ q > k then 0
  else if h₂ : p = n ∧ q = k then 1
  else schr n k (p + 1) q + schr n k p (q + 1) + schr n k (p + 1) (q + 1)
termination_by (n + 1 - p) + (k + 1 - q)
decreasing_by all_goals omega

/-- `M(e, v, d) = (e+v+d)! / (e! v! d!)`, and `0` if an argument is negative. -/
def Mult (e v d : ℤ) : ℤ :=
  if e < 0 ∨ v < 0 ∨ d < 0 then 0 else
    ((e + v + d).toNat.factorial / (e.toNat.factorial * v.toNat.factorial * d.toNat.factorial) : ℕ)

/-- **Proposition 18 (a).** `2 R_a(δ_m) = S(0,0 → m,a)` and its two closed forms. -/
theorem prop_schroder_a (m a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    2 * SP.R (SP.staircase m) a = schr m a 0 0 ∧
      (2 * SP.R (SP.staircase m) a : ℚ) = (m - a + 1 : ℚ) * ∑ d ∈ range (a + 1),
        ((m + a - d).factorial : ℚ) / ((d.factorial : ℚ) * (m + 1 - d).factorial * (a - d).factorial) ∧
      (2 * SP.R (SP.staircase m) a : ℚ) = (m - a + 1 : ℚ) / (m + 1) * ∑ j ∈ range (a + 1),
        ((m + 1).choose (a - j) : ℚ) * (m + j).choose j := by
  sorry

/-- **Proposition 18 (b).** Truncated staircases. -/
theorem prop_schroder_b (m a s : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m) :
    (2 * SP.R (SP.truncStaircase m s) a : ℤ) = schr m a (m - s) 0 - schr m a (m - s) 1 := by
  sorry

/-- **Proposition 18 (c).** Reflection formula. -/
theorem prop_schroder_c (p q n k : ℕ) (hqp : q ≤ p) (hpn : p ≤ n) (hqk : q ≤ k) (hkn : k ≤ n) :
    (schr n k p q : ℤ) = ∑ d ∈ range (n + k + 2),
      (Mult ((n : ℤ) - p - d) ((k : ℤ) - q - d) d -
        Mult ((n : ℤ) - q + 1 - d) ((k : ℤ) - p - 1 - d) d) := by
  sorry

open Classical in
/-- `c_μ(j)`: tableaux in `SOOT(δ_{μ_1-1+j}/μ)` using each letter `μ_1, …, μ_1-1+j`. -/
noncomputable def cmu (μ : SP) (j : ℕ) : ℕ :=
  ((SP.SOOTL (SP.staircase (μ.part 0 - 1 + j)) μ.parts).filter fun T =>
    ∀ k, μ.part 0 ≤ k → k ≤ μ.part 0 - 1 + j → ∃ u, T.absv u = k).card

/-- **Theorem (thm:stpoly), binomial positivity.** For `m ≥ μ_1`,
  `|SOOT(δ_m/μ)| = ∑_{j=1}^{|μ|} c_μ(j) C(m-μ_1+1, j)`, and `c_μ(|μ|) = 2^{|μ|-ℓ} g^μ`. -/
theorem thm_stpoly_binom (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) :
    SP.sootCard (SP.staircase m) μ =
      ∑ j ∈ Finset.Icc 1 μ.size, cmu μ j * (m - μ.part 0 + 1).choose j := by
  sorry

theorem cmu_top (μ : SP) (hμ : 0 < μ.len) :
    cmu μ μ.size = 2 ^ (μ.size - μ.len) * SP.g μ SP.empty := by
  sorry

/-- **Theorem (thm:stpoly), polynomial form.** Degree `|μ|`, leading coefficient
  `2^{|μ|-ℓ(μ)} g^μ / |μ|!`, and vanishing at `m = μ_1 - 1`. Follows from `thm_stpoly_binom`
  and `cmu_top`. -/
theorem thm_stpoly (μ : SP) (hμ : 0 < μ.len) :
    ∃ P : ℚ[X], P.natDegree = μ.size ∧
      P.leadingCoeff = 2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℚ) / μ.size.factorial ∧
      P.eval ((μ.part 0 : ℚ) - 1) = 0 ∧
      ∀ m, μ.part 0 ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ := by
  sorry

/-- Vanishing one step below the range, for every polynomial that agrees with the counts
  (from `thm_stpoly` and uniqueness of interpolation). -/
theorem prop_vanish (μ : SP) (hμ : 0 < μ.len) (P : ℚ[X])
    (hP : ∀ m, μ.part 0 ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ) :
    P.eval ((μ.part 0 : ℚ) - 1) = 0 := by
  obtain ⟨Q, -, -, hQ0, hQ⟩ := thm_stpoly μ hμ
  have hinf : ((fun m : ℕ => (m : ℚ)) '' Set.Ici (μ.part 0)).Infinite :=
    (Set.Ici_infinite _).image Nat.cast_injective.injOn
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hinf.mono ?_
    rintro _ ⟨m, hm, rfl⟩
    show P.eval (m : ℚ) = Q.eval (m : ℚ)
    rw [hP m hm, hQ m hm]
  rw [hPQ, hQ0]

/-! ## Explicit staircase polynomials (proved in the note by interpolation + Theorem 19) -/

theorem T21_staircase (m : ℕ) (hm : 2 ≤ m) :
    (SP.T (SP.staircase m) 2 1 : ℚ) = (m - 1) * (m ^ 2 + m - 3) / 3 := by sorry
theorem T31_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.T (SP.staircase m) 3 1 : ℚ) = (m ^ 2 - 3) * (m ^ 2 - 4) / 3 := by sorry
theorem T32_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.T (SP.staircase m) 3 2 : ℚ) =
      (m - 2) * (2 * m ^ 4 + 4 * m ^ 3 - 17 * m ^ 2 - 34 * m + 60) / 15 := by sorry
theorem T41_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 1 : ℚ) = (m - 3) * (m ^ 4 + 3 * m ^ 3 - m ^ 2 - 13 * m - 15) / 5 := by
  sorry
theorem T42_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 2 : ℚ) =
      (m - 3) * (m ^ 5 + 3 * m ^ 4 - 8 * m ^ 3 - 36 * m ^ 2 + 16 * m + 60) / 9 := by sorry
theorem T43_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 3 : ℚ) =
      (m - 3) * (2 * m ^ 6 + 6 * m ^ 5 - 31 * m ^ 4 - 135 * m ^ 3 + 197 * m ^ 2 + 633 * m - 861) /
        63 := by sorry
theorem T51_staircase (m : ℕ) (hm : 5 ≤ m) :
    (SP.T (SP.staircase m) 5 1 : ℚ) =
      2 * (m + 2) * (m - 4) * (2 * m ^ 4 + 4 * m ^ 3 - m ^ 2 - 30 * m - 45) / 45 := by sorry

/-- The shape `(3,2,1)`. -/
def shape321 : SP := ⟨[3, 2, 1], by decide, by decide⟩

theorem soot321_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.sootCard (SP.staircase m) shape321 : ℚ) =
      (m - 2) * (m ^ 5 + 2 * m ^ 4 - 16 * m ^ 3 - 32 * m ^ 2 + 135 * m - 45) / 45 := by sorry

end ShiftedOOF
