import ShiftedOOF.Basic

set_option linter.style.header false

/-!
# Ivanov's factorial Schur `P`-functions and results (I1)–(I4)

`claims_AB.tex`, §1. The definitions are concrete; Ivanov's theorems are stated with `sorry`
(they are cited results, to be formalized later). Everything downstream uses exactly these
statements, so a later proof slots in without changing any other file.

Indexing of `a`: `a k` is the paper's `a_k` for `k ≥ 1` (`a 0` is unused); `a_1 = 0` is a
hypothesis where the paper needs it.
-/

namespace ShiftedOOF

open Finset MvPolynomial

variable {R : Type*} [Field R]

/-- `(x | a)^k = (x - a_1) ⋯ (x - a_k)`. -/
def facPow {K : Type*} [CommRing K] (x : K) (a : ℕ → K) (k : ℕ) : K :=
  ∏ s ∈ range k, (x - a (s + 1))

/-- Marked shifted tableaux without the diagonal condition (the `Q`-version). -/
structure IsMST {n ℓ : ℕ} {μ : Fin ℓ → ℕ} (T : Filling n ℓ μ) : Prop where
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

theorem IsMSTP.toIsMST {n ℓ : ℕ} {μ : Fin ℓ → ℕ} {T : Filling n ℓ μ} (h : IsMSTP T) :
    IsMST T :=
  ⟨h.row_mono, h.col_mono, h.primed_row, h.unprimed_col⟩

open Classical in
/-- All marked shifted tableaux of list shape `l`, entries `≤ n`. -/
noncomputable def MSTL (n : ℕ) (l : List ℕ) : Finset (Filling n l.length (fun i => l.get i)) :=
  univ.filter IsMST

/-- Ivanov's cell weight `x_{|v|} - sgn(v) a_{c+1}` as a polynomial. -/
noncomputable def cellPoly {n ℓ : ℕ} {μ : Fin ℓ → ℕ} (a : ℕ → R) (T : Filling n ℓ μ)
    (u : Cell ℓ μ) : MvPolynomial (Fin n) R :=
  if T.pr u then X (T u).1 + C (a (content u + 1)) else X (T u).1 - C (a (content u + 1))

/-- The tableau side of (I1), `Q`-version: sum over all marked shifted tableaux. -/
noncomputable def Qpoly (n : ℕ) (l : List ℕ) (a : ℕ → R) : MvPolynomial (Fin n) R :=
  ∑ T ∈ MSTL n l, ∏ u, cellPoly a T u

/-- The tableau side of (eq:tab), `P`-version: sum over `MST_P` (unprimed diagonal). -/
noncomputable def Ppoly (n : ℕ) (l : List ℕ) (a : ℕ → R) : MvPolynomial (Fin n) R :=
  ∑ T ∈ SP.MSTPL n l, ∏ u, cellPoly a T u

/-- Ivanov's symmetrization formula for `P_{μ;a}(x_1, …, x_n)`, in the field of rational
  functions:
  `1/(n-ℓ)! ∑_{w ∈ S_n} w( ∏_{i ≤ ℓ} (x_i|a)^{μ_i} ∏_{i ≤ ℓ, i < j ≤ n} (x_i+x_j)/(x_i-x_j) )`. -/
noncomputable def Psym (n : ℕ) (l : List ℕ) (a : ℕ → R) :
    FractionRing (MvPolynomial (Fin n) R) :=
  let x : Fin n → FractionRing (MvPolynomial (Fin n) R) := fun i => algebraMap _ _ (X i : MvPolynomial (Fin n) R)
  let A : ℕ → FractionRing (MvPolynomial (Fin n) R) := fun k => algebraMap _ _ (C (a k) : MvPolynomial (Fin n) R)
  ((n - l.length).factorial : FractionRing (MvPolynomial (Fin n) R))⁻¹ *
    ∑ w : Equiv.Perm (Fin n),
      (∏ i : Fin n, if h : i.val < l.length then facPow (x (w i)) A (l.get ⟨i, h⟩) else 1) *
        ∏ i : Fin n, ∏ j : Fin n,
          if i.val < l.length ∧ i < j then (x (w i) + x (w j)) / (x (w i) - x (w j)) else 1

/-- `x(λ) = (a_{λ_1+1}, …, a_{λ_n+1})`. -/
def xOf (la : SP) (a : ℕ → R) : Fin la.len → R := fun k => a (la.part k + 1)

/-- `H_a(λ) = ∏_k (a_{λ_k+1}|a)^{λ_k} ∏_{i<j} (a_{λ_i+1}+a_{λ_j+1})/(a_{λ_i+1}-a_{λ_j+1})`. -/
def Ha (la : SP) (a : ℕ → R) : R :=
  (∏ k ∈ range la.len, facPow (a (la.part k + 1)) a (la.part k)) *
    ∏ i ∈ range la.len, ∏ j ∈ range la.len,
      if i < j then
        (a (la.part i + 1) + a (la.part j + 1)) / (a (la.part i + 1) - a (la.part j + 1))
      else 1

/-- Adding one box to row `i` (0-based; `i = ℓ` appends a new row `1`). -/
def bump (l : List ℕ) (i : ℕ) : List ℕ :=
  if i < l.length then l.set i (l.getD i 0 + 1) else l ++ [1]

/-- `a_k = k - 1`, the specialization giving `P^*_μ`. -/
def astar (k : ℕ) : ℚ := (k : ℚ) - 1

/-! ## Ivanov's results (cited; `sorry` = not yet formalized) -/

/-- **(I1)** Ivanov, Thm 4.3 / Cor 4.4: `Q_{μ;a} = 2^{ℓ(μ)} P_{μ;a}` is the sum over all
  marked shifted tableaux. -/
theorem ivanov_Q_tab (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (a : ℕ → R) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) (Qpoly n μ.parts a) =
      2 ^ μ.len * Psym n μ.parts a := by
  sorry

/-- **(eq:tab)** The `P`-version of (I1), using `a_1 = 0` (diagonal cells contribute `x_{|T(u)|}`
  primed or not). Derived from `ivanov_Q_tab` in the note. -/
theorem eq_tab (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (a : ℕ → R) (ha1 : a 1 = 0) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) (Ppoly n μ.parts a) =
      Psym n μ.parts a := by
  sorry

/-- Symmetry of `P_{μ;a}` in `x_1, …, x_n` (by definition of `Psym`, transported by `eq_tab`). -/
theorem ppoly_symm (n : ℕ) (μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) (σ : Equiv.Perm (Fin n)) :
    rename σ (Ppoly n μ.parts a) = Ppoly n μ.parts a := by
  sorry

/-- **(I2)**, vanishing: Ivanov, Thm 5.3. -/
theorem ivanov_vanish (la μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) (hinj : Function.Injective a)
    (hμ : ¬ μ.Subset la) :
    eval (xOf la a) (Ppoly la.len μ.parts a) = 0 := by
  sorry

/-- **(I2)**, diagonal value: Ivanov, Thm 5.3. -/
theorem ivanov_diag (la : SP) (a : ℕ → R) (ha1 : a 1 = 0) (hinj : Function.Injective a) :
    eval (xOf la a) (Ppoly la.len la.parts a) = Ha la a := by
  sorry

/-- **(I3)** Pieri rule: Ivanov, Thm 6.2. -/
theorem ivanov_pieri (n : ℕ) (ν : SP) (a : ℕ → R) (ha1 : a 1 = 0) :
    Ppoly n ν.parts a * (∑ i, X i - ∑ j ∈ range ν.len, C (a (ν.part j + 1))) =
      ∑ i ∈ range (ν.len + 1),
        if (bump ν.parts i).Pairwise (· > ·) then Ppoly n (bump ν.parts i) a else 0 := by
  sorry

/-- **(I4)** Ivanov, Thm 1.6 / 7.4: `g^{λ/μ} = g^λ P^*_μ(λ_1, …, λ_n) / (N)_m`. -/
theorem ivanov_I4 (la μ : SP) (h : μ.Subset la) :
    (SP.g la μ : ℚ) =
      SP.g la SP.empty * eval (fun k : Fin la.len => (la.part k : ℚ)) (Ppoly la.len μ.parts astar) /
        la.size.descFactorial μ.size := by
  sorry

/-- The shifted hook-length (Thrall/Schur) formula for `g^λ`. -/
theorem g_formula (la : SP) :
    (SP.g la SP.empty : ℚ) =
      la.size.factorial / (∏ k ∈ range la.len, ((la.part k).factorial : ℚ)) *
        ∏ i ∈ range la.len, ∏ j ∈ range la.len,
          if i < j then ((la.part i : ℚ) - la.part j) / ((la.part i : ℚ) + la.part j) else 1 := by
  sorry

/-! ## Connector: Theorem A from (I1), symmetry and (I4) -/

/-- **Theorem A (shifted Okounkov–Olshanski formula).** Depends only on `theorem_A`
  (proved) and on the cited `eq_tab`, `ppoly_symm`, `ivanov_I4`. -/
theorem theorem_A_full (la μ : SP) (h : μ.Subset la) :
    (SP.g la μ : ℚ) = SP.g la SP.empty / la.size.descFactorial μ.size *
        ∑ T ∈ SP.SOOTL la μ.parts, ∏ u, factor la.toStrictPart.lam T u ∧
      ∀ T ∈ SP.SOOTL la μ.parts, ∀ u, 1 ≤ factor la.toStrictPart.lam T u := by
  have ha1 : astar 1 = 0 := by simp [astar]
  refine theorem_A la.toStrictPart (fun x => eval x (Ppoly la.len μ.parts astar)) ?_ ?_
    _ _ _ _ ?_
  · intro σ x
    rw [← eval_rename, ppoly_symm _ _ _ ha1]
  · intro x
    simp only [Ppoly, map_sum, map_prod, cellPoly, apply_ite (eval x), eval_X, eval_C, map_add,
      map_sub, tabWeight, astar]
    push_cast
    simp
    rfl
  · rw [ivanov_I4 la μ h]
    congr 3

end ShiftedOOF
