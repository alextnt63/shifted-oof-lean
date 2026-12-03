/-
  Row lemma (Lemma 1) and the flag remark (Remark after it) from `claims_AB.tex`.
  Core Lean 4 only, no Mathlib.

  Model of one row of a marked shifted tableau T ∈ MST_P(μ, n):
  the cells of row i are u_0, u_1, ..., u_{L-1} with contents 0, 1, ..., L-1.
  Cell u_t holds |T(u_t)| = k t ∈ [1, n], primed or unprimed (`primed t`).
  Marked order 1' < 1 < 2' < 2 < ...: encode k' as 2k-1 and k as 2k.
  λ is given by `lam : Nat → Nat` on indices 1..n, strictly decreasing and positive.
  g(u_t) = λ_{n+1-k_t} - t.
-/

namespace ShiftedOOF

/-- Code of a marked letter in the order 1' < 1 < 2' < 2 < ⋯ . -/
def code (k : Nat) (p : Bool) : Nat := if p then 2 * k - 1 else 2 * k

/-- One row of a marked shifted tableau with entries ≤ n, of length L.
  Only the row conditions are needed: weak increase in the marked order and
  "a primed k' occurs at most once per row". (Column conditions and the diagonal
  rule play no role in the lemma.) -/
structure Row (n L : Nat) where
  k : Nat → Nat
  primed : Nat → Bool
  k_pos : ∀ t, t < L → 1 ≤ k t
  k_le : ∀ t, t < L → k t ≤ n
  mono : ∀ t, t + 1 < L → code (k t) (primed t) ≤ code (k (t + 1)) (primed (t + 1))
  primed_once : ∀ t t', t < t' → t' < L → primed t = true → primed t' = true → k t ≠ k t'

/-- λ = (λ_1 > ⋯ > λ_n > 0), indices 1..n. -/
structure StrictPart (n : Nat) where
  lam : Nat → Nat
  strict : ∀ i j, 1 ≤ i → i < j → j ≤ n → lam j < lam i
  pos : ∀ i, 1 ≤ i → i ≤ n → 0 < lam i

/-- g(u_t) = λ_{r_t} - c(u_t), with r_t = n + 1 - |T(u_t)| and c(u_t) = t. -/
def gval {n L : Nat} (lp : StrictPart n) (R : Row n L) (t : Nat) : Int :=
  (lp.lam (n + 1 - R.k t) : Int) - (t : Int)

/-! ## Abstract part: a discrete intermediate value theorem -/

/-- Every sequence that becomes `≤ 0` somewhere has a first such index. -/
theorem first_nonpos (g : Nat → Int) :
    ∀ s, (∃ r, r ≤ s ∧ g r ≤ 0) → ∃ t, t ≤ s ∧ g t ≤ 0 ∧ ∀ r, r < t → 0 < g r := by
  intro s
  induction s with
  | zero =>
    intro ⟨r, hr, hg⟩
    have : r = 0 := by omega
    subst this
    exact ⟨0, Nat.le_refl 0, hg, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ s ih =>
    intro ⟨r, hr, hg⟩
    by_cases h : ∃ r, r ≤ s ∧ g r ≤ 0
    · obtain ⟨t, ht, hgt, hmin⟩ := ih h
      exact ⟨t, by omega, hgt, hmin⟩
    · have hr' : r = s + 1 := by
        apply Classical.byContradiction
        intro hne
        exact h ⟨r, by omega, hg⟩
      subst hr'
      refine ⟨s + 1, Nat.le_refl _, hg, fun q hq => ?_⟩
      apply Classical.byContradiction
      intro hneg
      exact h ⟨q, by omega, by omega⟩

/-- Abstract row lemma: if `g 0 > 0` and each step either does not decrease `g`
  or decreases it by exactly 1 onto an unprimed cell, then a negative value at `s`
  forces an unprimed zero strictly before `s`. -/
theorem row_lemma_abstract (g : Nat → Int) (unpr : Nat → Prop)
    (s : Nat) (h0 : 0 < g 0)
    (hstep : ∀ t, t < s → g t ≤ g (t + 1) ∨ (g (t + 1) = g t - 1 ∧ unpr (t + 1)))
    (hs : g s < 0) :
    ∃ t, t < s ∧ g t = 0 ∧ unpr t := by
  obtain ⟨t, hts, hgt, hmin⟩ := first_nonpos g s ⟨s, Nat.le_refl s, by omega⟩
  cases t with
  | zero => omega
  | succ t =>
    have hprev := hmin t (Nat.lt_succ_self t)
    rcases hstep t (by omega) with h | ⟨h, hu⟩
    · omega
    · have hz : g (t + 1) = 0 := by omega
      have hne : t + 1 ≠ s := by
        intro e
        subst e
        omega
      exact ⟨t + 1, by omega, hz, hu⟩

/-! ## Tableau part: steps (1)–(3) of the proof -/

/-- Along a row, |T(u_t)| weakly increases. -/
theorem Row.k_mono {n L : Nat} (R : Row n L) (t : Nat) (ht : t + 1 < L) :
    R.k t ≤ R.k (t + 1) := by
  have hm := R.mono t ht
  have h1 := R.k_pos t (by omega)
  cases hp : R.primed t <;> cases hq : R.primed (t + 1) <;>
    simp only [code, hp, hq] at hm <;> simp at hm <;> omega

/-- Step (3): if |T(u_{t+1})| = |T(u_t)|, then u_{t+1} is unprimed. -/
theorem Row.unprimed_of_eq {n L : Nat} (R : Row n L) (t : Nat) (ht : t + 1 < L)
    (heq : R.k t = R.k (t + 1)) : R.primed (t + 1) = false := by
  have hm := R.mono t ht
  have h1 := R.k_pos t (by omega)
  cases hq : R.primed (t + 1) with
  | false => rfl
  | true =>
    cases hp : R.primed t with
    | true => exact absurd heq (R.primed_once t (t + 1) (by omega) ht hp hq)
    | false =>
      -- unprimed k ≤ primed k' is impossible: 2k ≤ 2k - 1
      simp only [code, hp, hq] at hm
      simp at hm
      omega

/-- Step (1): g(u_0) > 0. -/
theorem gval_zero_pos {n L : Nat} (lp : StrictPart n) (R : Row n L) (hL : 0 < L) :
    0 < gval lp R 0 := by
  have h1 := R.k_pos 0 hL
  have h2 := R.k_le 0 hL
  have hp := lp.pos (n + 1 - R.k 0) (by omega) (by omega)
  unfold gval
  omega

/-- Step (2)+(3): either g does not decrease from u_t to u_{t+1}, or it drops by
  exactly 1 and u_{t+1} is unprimed. Uses strictness of λ. -/
theorem gval_step {n L : Nat} (lp : StrictPart n) (R : Row n L) (t : Nat) (ht : t + 1 < L) :
    gval lp R t ≤ gval lp R (t + 1) ∨
      (gval lp R (t + 1) = gval lp R t - 1 ∧ R.primed (t + 1) = false) := by
  have hk := R.k_mono t ht
  have a1 := R.k_pos t (by omega)
  have a2 := R.k_le t (by omega)
  have b1 := R.k_pos (t + 1) ht
  have b2 := R.k_le (t + 1) ht
  by_cases heq : R.k t = R.k (t + 1)
  · right
    refine ⟨?_, R.unprimed_of_eq t ht heq⟩
    unfold gval
    rw [heq]
    omega
  · left
    have hs := lp.strict (n + 1 - R.k (t + 1)) (n + 1 - R.k t) (by omega) (by omega) (by omega)
    unfold gval
    omega

/-- **Lemma 1 (row lemma).** If some cell u_s of the row has g(u_s) < 0, then some
  unprimed cell u_t strictly to its left has g(u_t) = 0.
  (The paper assumes u_s unprimed; that hypothesis is not needed.) -/
theorem row_lemma {n L : Nat} (lp : StrictPart n) (R : Row n L) (s : Nat) (hsL : s < L)
    (hs : gval lp R s < 0) :
    ∃ t, t < s ∧ R.primed t = false ∧ gval lp R t = 0 := by
  obtain ⟨t, hts, hz, hu⟩ :=
    row_lemma_abstract (gval lp R) (fun t => R.primed t = false) s
      (gval_zero_pos lp R (by omega))
      (fun t ht => gval_step lp R t (by omega))
      hs
  exact ⟨t, hts, hu, hz⟩

/-- A primed cell u_{t+1} starts a new block: |T(u_t)| < |T(u_{t+1})|. -/
theorem Row.k_lt_of_primed {n L : Nat} (R : Row n L) (t : Nat) (ht : t + 1 < L)
    (hq : R.primed (t + 1) = true) : R.k t < R.k (t + 1) := by
  have hk := R.k_mono t ht
  have hne : R.k t ≠ R.k (t + 1) := by
    intro heq
    have := R.unprimed_of_eq t ht heq
    rw [hq] at this
    exact Bool.noConfusion this
  omega

/-- **Remark (flag).** If g(u) > 0 for every unprimed cell of the row, then
  g(u) > 0 for every cell of the row. -/
theorem flag_remark {n L : Nat} (lp : StrictPart n) (R : Row n L)
    (hunpr : ∀ t, t < L → R.primed t = false → 0 < gval lp R t) :
    ∀ t, t < L → 0 < gval lp R t := by
  intro t
  induction t with
  | zero => intro h; exact gval_zero_pos lp R h
  | succ t ih =>
    intro ht
    cases hq : R.primed (t + 1) with
    | false => exact hunpr (t + 1) ht hq
    | true =>
      have hlt := R.k_lt_of_primed t ht hq
      have a2 := R.k_le t (by omega)
      have a1 := R.k_pos t (by omega)
      have b1 := R.k_pos (t + 1) ht
      have b2 := R.k_le (t + 1) ht
      have hs := lp.strict (n + 1 - R.k (t + 1)) (n + 1 - R.k t) (by omega) (by omega) (by omega)
      have hprev := ih (by omega)
      unfold gval at hprev ⊢
      omega

end ShiftedOOF

/-! ## Sanity checks: no `sorry`, only standard axioms -/
#print axioms ShiftedOOF.row_lemma
#print axioms ShiftedOOF.flag_remark
