import Mathlib
import ShiftedOOF.RowLemma

set_option linter.style.header false

/-!
# Theorem A (shifted Okounkov–Olshanski formula), conditional on Ivanov

`claims_AB.tex`, Theorem A. Ivanov's results are **not** formalized; they enter as hypotheses:

* `hsym`  — symmetry of `P*_μ` in `x_1, …, x_n` (by definition, via symmetrization);
* `htab`  — (I1): the marked-tableau expansion of `P*_μ` with `a_{c+1} = c`;
* `hI4`   — (I4): `g^{λ/μ} = g^λ · P*_μ(λ_1, …, λ_n) / (N)_m`.

What *is* proved: after reversing the variables, the tableau sum collapses to `SOOT(λ/μ)`
(using the row lemma), and every factor of every remaining term is `≥ 1`.

## Conventions
* A cell of the shifted diagram of `μ` is written `⟨i, t⟩` with row `i < ℓ` (0-based) and
  content `t < μ i`; in the paper's coordinates it is `(i+1, i+1+t)`. The cell below `⟨i, t⟩`
  in the same column is `⟨i+1, t-1⟩`.
* An entry is `(k, p) : Fin n × Bool`; it stands for the letter `(k+1)'` if `p` and `k+1` if not.
* `λ` is `lp : StrictPart n`, parts `lp.lam 1 > ⋯ > lp.lam n > 0`.
-/

namespace ShiftedOOF

open Finset

variable {n ℓ : ℕ} {μ : Fin ℓ → ℕ}

/-- Cells of the shifted diagram of `μ`, as (row, content). -/
abbrev Cell (ℓ : ℕ) (μ : Fin ℓ → ℕ) := (i : Fin ℓ) × Fin (μ i)

/-- A filling of the shifted diagram of `μ` by marked letters `1' < 1 < ⋯ < n' < n`. -/
abbrev Filling (n ℓ : ℕ) (μ : Fin ℓ → ℕ) := Cell ℓ μ → Fin n × Bool

namespace Filling

variable (T : Filling n ℓ μ) (u : Cell ℓ μ)

/-- `|T(u)|` ∈ `[1, n]`. -/
def absv : ℕ := (T u).1.val + 1
/-- `T(u)` is primed. -/
def pr : Bool := (T u).2
/-- Position of `T(u)` in the marked order. -/
def cd : ℕ := code (T.absv u) (T.pr u)
/-- `r(u) = n + 1 - |T(u)|`. -/
def r : ℕ := n - (T u).1.val

end Filling

/-- Content `c(u)`. -/
def content (u : Cell ℓ μ) : ℕ := u.2.val

/-- Marked shifted tableau of shape `μ`, entries `≤ n`, unprimed diagonal (`MST_P(μ, n)`). -/
structure IsMSTP (T : Filling n ℓ μ) : Prop where
  row_mono : ∀ (i : Fin ℓ) (t : ℕ) (h : t + 1 < μ i),
    T.cd ⟨i, ⟨t, by omega⟩⟩ ≤ T.cd ⟨i, ⟨t + 1, h⟩⟩
  col_mono : ∀ (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μ i) (ht' : t' < μ i'),
    i.val + 1 = i'.val → i.val + t = i'.val + t' → T.cd ⟨i, ⟨t, ht⟩⟩ ≤ T.cd ⟨i', ⟨t', ht'⟩⟩
  primed_row : ∀ (i : Fin ℓ) (t t' : ℕ) (ht : t < μ i) (ht' : t' < μ i), t < t' →
    T.pr ⟨i, ⟨t, ht⟩⟩ = true → T.pr ⟨i, ⟨t', ht'⟩⟩ = true →
    T.absv ⟨i, ⟨t, ht⟩⟩ ≠ T.absv ⟨i, ⟨t', ht'⟩⟩
  unprimed_col : ∀ (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μ i) (ht' : t' < μ i'), i < i' →
    i.val + t = i'.val + t' →
    T.pr ⟨i, ⟨t, ht⟩⟩ = false → T.pr ⟨i', ⟨t', ht'⟩⟩ = false →
    T.absv ⟨i, ⟨t, ht⟩⟩ ≠ T.absv ⟨i', ⟨t', ht'⟩⟩
  diag : ∀ (i : Fin ℓ) (h : 0 < μ i), T.pr ⟨i, ⟨0, h⟩⟩ = false

open Classical in
/-- `MST_P(μ, n)` as a finite set. -/
noncomputable def MSTP (n ℓ : ℕ) (μ : Fin ℓ → ℕ) : Finset (Filling n ℓ μ) :=
  univ.filter IsMSTP

open Classical in
/-- `SOOT(λ/μ)`: tableaux in `MST_P(μ, n)` with `g(u) = λ_{r(u)} - c(u) > 0` for every
  unprimed cell. -/
noncomputable def SOOT (lam : ℕ → ℕ) (n ℓ : ℕ) (μ : Fin ℓ → ℕ) : Finset (Filling n ℓ μ) :=
  (MSTP n ℓ μ).filter fun T => ∀ u, T.pr u = false → 0 < (lam (T.r u) : ℤ) - content u

/-- Ivanov's weight (I1) with `a_{c+1} = c`: `x_k - c` for `k`, `x_k + c` for `k'`. -/
def tabWeight (x : Fin n → ℚ) (T : Filling n ℓ μ) : ℚ :=
  ∏ u, if T.pr u then x (T u).1 + (content u : ℚ) else x (T u).1 - (content u : ℚ)

/-- The factor of a cell in Theorem A: `λ_{r(u)} - c(u)` (unprimed), `λ_{r(u)} + c(u)` (primed). -/
def factor (lam : ℕ → ℕ) (T : Filling n ℓ μ) (u : Cell ℓ μ) : ℚ :=
  if T.pr u then (lam (T.r u) : ℚ) + content u else (lam (T.r u) : ℚ) - content u

/-! ## Bridge to the row lemma -/

/-- Row `i` of a tableau, as a `Row` of `RowLemma`. -/
def rowOf (T : Filling n ℓ μ) (hT : IsMSTP T) (i : Fin ℓ) : Row n (μ i) where
  k t := if h : t < μ i then T.absv ⟨i, ⟨t, h⟩⟩ else 1
  primed t := if h : t < μ i then T.pr ⟨i, ⟨t, h⟩⟩ else false
  k_pos t ht := by simp [ht, Filling.absv]
  k_le t ht := by
    have := (T ⟨i, ⟨t, ht⟩⟩).1.isLt
    simp only [ht, dite_true, Filling.absv]
    omega
  mono t ht := by
    have h1 : t < μ i := by omega
    have := hT.row_mono i t ht
    simpa [h1, ht, Filling.cd] using this
  primed_once t t' htt' ht' hp hp' := by
    have h1 : t < μ i := by omega
    simp only [h1, ht', dite_true] at hp hp' ⊢
    exact hT.primed_row i t t' h1 ht' htt' hp hp'

theorem rowOf_primed (T : Filling n ℓ μ) (hT : IsMSTP T) (i : Fin ℓ) (t : ℕ) (h : t < μ i) :
    (rowOf T hT i).primed t = T.pr ⟨i, ⟨t, h⟩⟩ := by
  simp [rowOf, h]

theorem gval_rowOf (lp : StrictPart n) (T : Filling n ℓ μ) (hT : IsMSTP T) (i : Fin ℓ)
    (t : ℕ) (h : t < μ i) :
    gval lp (rowOf T hT i) t = (lp.lam (T.r ⟨i, ⟨t, h⟩⟩) : ℤ) - t := by
  simp only [gval, rowOf, h, dite_true, Filling.absv, Filling.r]
  rw [show n + 1 - ((T ⟨i, ⟨t, h⟩⟩).1.val + 1) = n - (T ⟨i, ⟨t, h⟩⟩).1.val by omega]

/-! ## The two facts behind Theorem A -/

/-- A tableau outside `SOOT` contributes `0` (Lemma 1 for negative factors). -/
theorem prod_factor_eq_zero (lp : StrictPart n) (T : Filling n ℓ μ) (hT : IsMSTP T)
    (hn : ¬ ∀ u, T.pr u = false → 0 < (lp.lam (T.r u) : ℤ) - content u) :
    ∏ u, factor lp.lam T u = 0 := by
  push Not at hn
  obtain ⟨⟨i, ⟨s, hs⟩⟩, hpr, hle⟩ := hn
  -- a cell with an unprimed factor equal to zero kills the product
  have kill : ∀ (t : ℕ) (ht : t < μ i), T.pr ⟨i, ⟨t, ht⟩⟩ = false →
      (lp.lam (T.r ⟨i, ⟨t, ht⟩⟩) : ℤ) - t = 0 → ∏ u, factor lp.lam T u = 0 := by
    intro t ht hp hz
    apply Finset.prod_eq_zero (i := ⟨i, ⟨t, ht⟩⟩) (Finset.mem_univ _)
    have hq : ((((lp.lam (T.r ⟨i, ⟨t, ht⟩⟩) : ℤ) - t : ℤ)) : ℚ) = 0 := by rw [hz]; simp
    push_cast at hq
    simpa [factor, hp, content] using hq
  simp only [content] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hg : gval lp (rowOf T hT i) s < 0 := by rw [gval_rowOf lp T hT i s hs]; exact hlt
    obtain ⟨t, hts, htp, htz⟩ := row_lemma lp (rowOf T hT i) s hs hg
    have ht : t < μ i := by omega
    rw [rowOf_primed T hT i t ht] at htp
    rw [gval_rowOf lp T hT i t ht] at htz
    exact kill t ht htp htz
  · exact kill s hs hpr heq

/-- Every factor of a term indexed by `SOOT` is `≥ 1`. -/
theorem one_le_factor (lp : StrictPart n) (T : Filling n ℓ μ) (hT : T ∈ SOOT lp.lam n ℓ μ)
    (u : Cell ℓ μ) : 1 ≤ factor lp.lam T u := by
  classical
  simp only [SOOT, Finset.mem_filter] at hT
  have hk := (T u).1.isLt
  have hpos := lp.pos (T.r u) (by simp only [Filling.r]; omega) (by simp only [Filling.r]; omega)
  unfold factor
  cases hp : T.pr u with
  | true =>
    simp only [↓reduceIte]
    have : (1 : ℚ) ≤ lp.lam (T.r u) := by exact_mod_cast hpos
    have : (0 : ℚ) ≤ content u := by positivity
    linarith
  | false =>
    have h := hT.2 u hp
    have h1 : (1 : ℤ) ≤ (lp.lam (T.r u) : ℤ) - content u := h
    have h2 : (1 : ℚ) ≤ (((lp.lam (T.r u) : ℤ) - content u : ℤ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    simpa using h2

/-- The reversed tableau sum collapses to `SOOT`. -/
theorem tabSum_rev_eq_soot (lp : StrictPart n) :
    ∑ T ∈ MSTP n ℓ μ, tabWeight (fun k : Fin n => (lp.lam (n - k.val) : ℚ)) T =
      ∑ T ∈ SOOT lp.lam n ℓ μ, ∏ u, factor lp.lam T u := by
  classical
  have hw : ∀ T : Filling n ℓ μ,
      tabWeight (fun k : Fin n => (lp.lam (n - k.val) : ℚ)) T = ∏ u, factor lp.lam T u :=
    fun T => rfl
  simp only [hw]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro T hT hnot
  simp only [MSTP, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  simp only [MSTP, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
  exact prod_factor_eq_zero lp T hT (hnot hT)

/-! ## Theorem A -/

/-- **Theorem A (conditional on Ivanov).** -/
theorem theorem_A (lp : StrictPart n) (Pstar : (Fin n → ℚ) → ℚ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℚ), Pstar (x ∘ σ) = Pstar x)
    (htab : ∀ x, Pstar x = ∑ T ∈ MSTP n ℓ μ, tabWeight x T)
    (gskew glam : ℚ) (N m : ℕ)
    (hI4 : gskew = glam * Pstar (fun k : Fin n => (lp.lam (k.val + 1) : ℚ)) / N.descFactorial m) :
    gskew = glam / N.descFactorial m * ∑ T ∈ SOOT lp.lam n ℓ μ, ∏ u, factor lp.lam T u ∧
      ∀ T ∈ SOOT lp.lam n ℓ μ, ∀ u, 1 ≤ factor lp.lam T u := by
  refine ⟨?_, fun T hT u => one_le_factor lp T hT u⟩
  -- reverse the variables: x_k = λ_{n+1-k}
  have hrev : (fun k : Fin n => (lp.lam (n - k.val) : ℚ)) =
      (fun k : Fin n => (lp.lam (k.val + 1) : ℚ)) ∘ Fin.revPerm := by
    funext k
    simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  rw [hI4, ← hsym Fin.revPerm, ← hrev, htab, tabSum_rev_eq_soot]
  ring

end ShiftedOOF

#print axioms ShiftedOOF.theorem_A
