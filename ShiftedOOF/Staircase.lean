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

/-! ### `g^μ > 0`: the row-reading tableau -/

theorem g_pos (la μ : SP) : 0 < SP.g la μ := by
  classical
  set S := SP.skewCells la μ
  let rk : ℕ × ℕ → ℕ := fun u => (S.filter fun v => toLex v < toLex u).card
  have rk_lt : ∀ u ∈ S, rk u < S.card := fun u hu =>
    card_lt_card (filter_ssubset.2 ⟨u, hu, lt_irrefl _⟩)
  have rk_mono : ∀ u ∈ S, ∀ v, toLex u < toLex v → rk u < rk v := by
    intro u hu v huv
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, mem_filter.2 ⟨hu, huv⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
    · intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans huv⟩
  let T : S → Fin S.card := fun u => ⟨rk u.1, rk_lt u.1 u.2⟩
  have hinj : Function.Injective T := by
    intro u v h
    simp only [T, Fin.mk.injEq] at h
    rcases lt_trichotomy (toLex u.1) (toLex v.1) with h' | h' | h'
    · exact absurd h (rk_mono _ u.2 _ h').ne
    · exact Subtype.ext (toLex.injective h')
    · exact absurd h (rk_mono _ v.2 _ h').ne'
  have hT : SP.IsSYT la μ T := by
    refine ⟨(Fintype.bijective_iff_injective_and_card T).2 ⟨hinj, by simp⟩, ?_, ?_⟩
    · intro u v h1 h2
      show rk u.1 < rk v.1
      apply rk_mono _ u.2
      rw [Prod.Lex.toLex_lt_toLex]
      right; exact ⟨h1.symm, by omega⟩
    · intro u v h1 h2
      show rk u.1 < rk v.1
      apply rk_mono _ u.2
      rw [Prod.Lex.toLex_lt_toLex]
      left; omega
  apply card_pos.2 ⟨T, ?_⟩
  simp [SP.SYT, hT]

/-! ### The connector -/

/-- `binom(X - b, j)` as a polynomial, `b = μ_1 - 1`. -/
noncomputable def binomPoly (b : ℚ) (j : ℕ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * (descPochhammer ℚ j).comp (X - C b)

theorem binomPoly_monicPart (b : ℚ) (j : ℕ) :
    ((descPochhammer ℚ j).comp (X - C b)).Monic ∧
      ((descPochhammer ℚ j).comp (X - C b)).natDegree = j := by
  have h1 : (X - C b).Monic := monic_X_sub_C b
  have h2 : (X - C b).natDegree = 1 := natDegree_X_sub_C b
  refine ⟨(monic_descPochhammer ℚ j).comp h1 (by rw [h2]; norm_num), ?_⟩
  rw [natDegree_comp, h2, descPochhammer_natDegree, mul_one]

theorem binomPoly_natDegree_le (b : ℚ) (j : ℕ) : (binomPoly b j).natDegree ≤ j := by
  unfold binomPoly
  exact (natDegree_C_mul_le _ _).trans (binomPoly_monicPart b j).2.le

theorem binomPoly_coeff (b : ℚ) (j : ℕ) : (binomPoly b j).coeff j = (j.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [coeff_C_mul]
  obtain ⟨hm, hd⟩ := binomPoly_monicPart b j
  have : ((descPochhammer ℚ j).comp (X - C b)).coeff j = 1 := by
    have := hm.leadingCoeff; rwa [leadingCoeff, hd] at this
  rw [this, mul_one]

theorem binomPoly_eval (b : ℚ) (j N : ℕ) :
    (binomPoly b j).eval ((N : ℚ) + b) = (N.choose j : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_comp]
  simp only [eval_sub, eval_X, eval_C, add_sub_cancel_right]
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem binomPoly_eval_b (b : ℚ) (j : ℕ) (hj : 1 ≤ j) : (binomPoly b j).eval b = 0 := by
  have := binomPoly_eval b j 0
  simp only [Nat.cast_zero, zero_add] at this
  rw [this, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- **Theorem (thm:stpoly), polynomial form.** Degree `|μ|`, leading coefficient
  `2^{|μ|-ℓ(μ)} g^μ / |μ|!`, and vanishing at `m = μ_1 - 1`. Follows from `thm_stpoly_binom`
  and `cmu_top`. -/
theorem thm_stpoly (μ : SP) (hμ : 0 < μ.len) :
    ∃ P : ℚ[X], P.natDegree = μ.size ∧
      P.leadingCoeff = 2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℚ) / μ.size.factorial ∧
      P.eval ((μ.part 0 : ℚ) - 1) = 0 ∧
      ∀ m, μ.part 0 ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ := by
  set b : ℚ := (μ.part 0 : ℚ) - 1
  set s := μ.size
  let P : ℚ[X] := ∑ j ∈ Icc 1 s, C (cmu μ j : ℚ) * binomPoly b j
  have hdeg : P.natDegree ≤ s := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((binomPoly_natDegree_le b j).trans (mem_Icc.1 hj).2)
  have hs1 : 1 ≤ s := by
    have hp : 0 < μ.part 0 := by
      have : 0 < μ.parts.length := hμ
      simp only [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
        Option.getD_some]
      exact μ.pos _ (List.getElem_mem this)
    have : μ.part 0 ≤ s := by
      have : 0 < μ.parts.length := hμ
      simp only [s, SP.size, SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
        Option.getD_some]
      exact List.le_sum_of_mem (List.getElem_mem this)
    omega
  have hcoeff : P.coeff s = (cmu μ s : ℚ) * (s.factorial : ℚ)⁻¹ := by
    simp only [P, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_eq_single s]
    · rw [binomPoly_coeff]
    · intro j hj hjs
      have : j < s := lt_of_le_of_ne (mem_Icc.1 hj).2 hjs
      rw [coeff_eq_zero_of_natDegree_lt ((binomPoly_natDegree_le b j).trans_lt this), mul_zero]
    · intro h; exact absurd (mem_Icc.2 ⟨hs1, le_rfl⟩) h
  have hc : (cmu μ s : ℚ) = 2 ^ (s - μ.len) * (SP.g μ SP.empty : ℚ) := by
    rw [cmu_top μ hμ]; push_cast; ring
  have hne : P.coeff s ≠ 0 := by
    rw [hcoeff, hc]
    have := g_pos μ SP.empty
    positivity
  have hnd : P.natDegree = s := le_antisymm hdeg (le_natDegree_of_ne_zero hne)
  refine ⟨P, hnd, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hnd, hcoeff, hc, div_eq_mul_inv]
  · simp only [P, eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_eq_zero
    intro j hj
    rw [binomPoly_eval_b b j (mem_Icc.1 hj).1, mul_zero]
  · intro m hm
    rw [thm_stpoly_binom μ hμ m hm]
    simp only [P, eval_finsetSum, eval_mul, eval_C]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have : (m : ℚ) = ((m - μ.part 0 + 1 : ℕ) : ℚ) + b := by
      simp only [b]; push_cast [Nat.cast_sub hm]; ring
    rw [this, binomPoly_eval]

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

#print axioms ShiftedOOF.thm_stpoly
