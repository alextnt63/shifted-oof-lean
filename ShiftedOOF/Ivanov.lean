import ShiftedOOF.Basic

set_option linter.style.header false

/-!
# Ivanov's factorial Schur `P`-functions and results (I1)–(I4)

`claims_AB.tex`, §1. The definitions are concrete; Ivanov's theorems are stated with `sorry`
and named `*_cited` (they are cited results). Everything downstream uses exactly these
statements, so a later proof slots in without changing any other file. The paper's own steps
(`eq_tab_charZero`, `ppoly_symm`) are proved from them.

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

/-! ## Ivanov's results (cited; `sorry` = not formalized), named `*_cited` -/

/-- 📚 **Cited: (I1)**, V. N. Ivanov, *Interpolation analogues of Schur `Q`-functions*,
  Zap. Nauchn. Sem. POMI 307 (2004), 99–119 (= J. Math. Sci. 131 (2005), 5495–5507;
  arXiv:math/0305419), Thm 4.3 and Cor 4.4: `Q_{μ;a} = 2^{ℓ(μ)} P_{μ;a}` is the sum over all
  marked shifted tableaux.

  Ivanov works over a field of characteristic `0` and with `a_1 = 0`; both are needed for
  the statement in this form: for `n = 1`, `μ = (1)` the two sides are `2x` and `2(x - a_1)`,
  and in characteristic `3` with `n = 4`, `μ = (1)` the factor `1/(n-ℓ)! = 1/3!` is `0`. -/
theorem ivanov_Q_tab_cited [CharZero R] (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (a : ℕ → R)
    (ha1 : a 1 = 0) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) (Qpoly n μ.parts a) =
      2 ^ μ.len * Psym n μ.parts a := by
  sorry

/-! ## From `Q`-tableaux to `P`-tableaux: the diagonal primes are free -/

section Chains

variable {n ℓ : ℕ} {μ : Fin ℓ → ℕ} {T : Filling n ℓ μ}

theorem code_true_iv (k : ℕ) : code k true = 2 * k - 1 := rfl
theorem code_false_iv (k : ℕ) : code k false = 2 * k := rfl

theorem Filling.absv_pos (T : Filling n ℓ μ) (u : Cell ℓ μ) : 1 ≤ T.absv u := by
  simp [Filling.absv]

/-- The marked order is weakly increasing along a row, over any distance. -/
theorem IsMST.cd_row_le (hT : IsMST T) (i : Fin ℓ) (t t' : ℕ) (ht' : t' < μ i) (h : t ≤ t') :
    T.cd ⟨i, ⟨t, by omega⟩⟩ ≤ T.cd ⟨i, ⟨t', ht'⟩⟩ := by
  induction t' with
  | zero =>
    have : t = 0 := by omega
    subst this
    exact le_refl _
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h1 | h1
    · exact le_trans (ih (by omega) (by omega)) (hT.row_mono i s ht')
    · have : t = s + 1 := by omega
      subst this
      exact le_refl _

/-- The marked order is weakly increasing down a column, over any distance (strict shape). -/
theorem IsMST.cd_col_le (hT : IsMST T) (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i) (d : ℕ) :
    ∀ (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μ i) (ht' : t' < μ i'),
      i.val + d = i'.val → t = t' + d → T.cd ⟨i, ⟨t, ht⟩⟩ ≤ T.cd ⟨i', ⟨t', ht'⟩⟩ := by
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
    have hj : i'.val - 1 < ℓ := by omega
    have hjl : (⟨i'.val - 1, hj⟩ : Fin ℓ) < i' := by
      rw [Fin.lt_def]
      show i'.val - 1 < i'.val
      omega
    have hm : t' + 1 < μ ⟨i'.val - 1, hj⟩ := by
      have := hμ _ _ hjl
      omega
    exact le_trans (ih i ⟨i'.val - 1, hj⟩ t (t' + 1) ht hm (by show i.val + d = i'.val - 1; omega)
      (by omega))
      (hT.col_mono ⟨i'.val - 1, hj⟩ i' (t' + 1) t' hm ht' (by show i'.val - 1 + 1 = i'.val; omega)
        (by show i'.val - 1 + (t' + 1) = i'.val + t'; omega))

/-- Replace the primes on the diagonal by `s`. -/
def setDiag (T : Filling n ℓ μ) (s : Fin ℓ → Bool) : Filling n ℓ μ :=
  fun u => ((T u).1, if u.2.val = 0 then s u.1 else (T u).2)

theorem setDiag_absv (T : Filling n ℓ μ) (s : Fin ℓ → Bool) (u : Cell ℓ μ) :
    (setDiag T s).absv u = T.absv u := rfl

theorem setDiag_pr (T : Filling n ℓ μ) (s : Fin ℓ → Bool) (u : Cell ℓ μ) :
    (setDiag T s).pr u = if u.2.val = 0 then s u.1 else T.pr u := rfl

theorem setDiag_cd (T : Filling n ℓ μ) (s : Fin ℓ → Bool) (u : Cell ℓ μ) :
    (setDiag T s).cd u = code (T.absv u) (if u.2.val = 0 then s u.1 else T.pr u) := rfl

theorem Filling.cd_eq (T : Filling n ℓ μ) (u : Cell ℓ μ) :
    T.cd u = code (T.absv u) (T.pr u) := rfl

theorem setDiag_setDiag (T : Filling n ℓ μ) (s s' : Fin ℓ → Bool) :
    setDiag (setDiag T s) s' = setDiag T s' := by
  funext u
  simp only [setDiag]
  split_ifs <;> rfl

/-- The diagonal primes of a marked shifted tableau can be changed arbitrarily. -/
theorem IsMST.setDiag (hT : IsMST T) (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i)
    (s : Fin ℓ → Bool) : IsMST (setDiag T s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t h
    have hm := hT.row_mono i t h
    rw [setDiag_cd, setDiag_cd]
    rw [Filling.cd_eq, Filling.cd_eq] at hm
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases h0 : t = 0
    · subst h0
      simp only [↓reduceIte]
      have h1 := T.absv_pos ⟨i, ⟨0, by omega⟩⟩
      simp only [Nat.zero_add] at hm ⊢
      cases hp : T.pr ⟨i, ⟨0, by omega⟩⟩ <;> cases hq : T.pr ⟨i, ⟨1, h⟩⟩ <;>
        cases hs : s i <;> simp only [hp, hq, code_true_iv, code_false_iv] at hm ⊢ <;>
        first | omega | (have := hT.primed_row i 0 1 (by omega) h (by omega) hp hq; omega)
    · simpa [h0] using hm
  · intro i i' t t' ht ht' h1 h2
    have hm := hT.col_mono i i' t t' ht ht' h1 h2
    rw [setDiag_cd, setDiag_cd]
    rw [Filling.cd_eq, Filling.cd_eq] at hm
    have ht0 : t ≠ 0 := by omega
    simp only [ht0, ↓reduceIte]
    by_cases h0 : t' = 0
    · subst h0
      simp only [↓reduceIte]
      have ha := T.absv_pos ⟨i, ⟨t, ht⟩⟩
      cases hp : T.pr ⟨i, ⟨t, ht⟩⟩ <;> cases hq : T.pr ⟨i', ⟨0, ht'⟩⟩ <;>
        cases hs : s i' <;> simp only [hp, hq, code_true_iv, code_false_iv] at hm ⊢ <;>
        first | omega |
          (have := hT.unprimed_col i i' t 0 ht ht' (by rw [Fin.lt_def]; omega) h2 hp hq; omega)
    · simpa [h0] using hm
  · intro i t t' ht ht' hlt hp hp'
    rw [setDiag_absv, setDiag_absv]
    rw [setDiag_pr] at hp hp'
    have ht0' : t' ≠ 0 := by omega
    simp only [ht0', ↓reduceIte] at hp'
    by_cases h0 : t = 0
    · subst h0
      have hc := hT.cd_row_le i 0 t' ht' (Nat.zero_le _)
      rw [Filling.cd_eq, Filling.cd_eq, hp', code_true_iv] at hc
      have ha := T.absv_pos ⟨i, ⟨0, ht⟩⟩
      cases hq : T.pr ⟨i, ⟨0, ht⟩⟩ with
      | true => exact hT.primed_row i 0 t' ht ht' hlt hq hp'
      | false =>
        rw [hq, code_false_iv] at hc
        omega
    · simp only [h0, ↓reduceIte] at hp
      exact hT.primed_row i t t' ht ht' hlt hp hp'
  · intro i i' t t' ht ht' hlt h2 hp hp'
    rw [setDiag_absv, setDiag_absv]
    rw [setDiag_pr] at hp hp'
    have hlt' : i.val < i'.val := hlt
    have ht0 : t ≠ 0 := by omega
    simp only [ht0, ↓reduceIte] at hp
    by_cases h0 : t' = 0
    · subst h0
      have hc := hT.cd_col_le hμ (i'.val - i.val) i i' t 0 ht ht' (by omega) (by omega)
      rw [Filling.cd_eq, Filling.cd_eq, hp, code_false_iv] at hc
      have ha := T.absv_pos ⟨i, ⟨t, ht⟩⟩
      cases hq : T.pr ⟨i', ⟨0, ht'⟩⟩ with
      | false => exact hT.unprimed_col i i' t 0 ht ht' hlt h2 hp hq
      | true =>
        rw [hq, code_true_iv] at hc
        omega
    · simp only [h0, ↓reduceIte] at hp'
      exact hT.unprimed_col i i' t t' ht ht' hlt h2 hp hp'

theorem isMSTP_iff (T : Filling n ℓ μ) :
    IsMSTP T ↔ IsMST T ∧ ∀ (i : Fin ℓ) (h : 0 < μ i), T.pr ⟨i, ⟨0, h⟩⟩ = false :=
  ⟨fun h => ⟨h.toIsMST, h.diag⟩, fun h => ⟨h.1.row_mono, h.1.col_mono, h.1.primed_row,
    h.1.unprimed_col, h.2⟩⟩

end Chains

theorem SP.get_strict (μ : SP) (i j : Fin μ.parts.length) (h : i < j) :
    μ.parts.get j < μ.parts.get i := by
  simpa using SP.getElem_lt (la := μ) (i := i.val) (j := j.val) h j.isLt

theorem SP.get_pos (μ : SP) (i : Fin μ.parts.length) : 0 < μ.parts.get i :=
  μ.pos _ (List.get_mem _ _)

open Classical in
/-- With `a_1 = 0`, the sum over all marked shifted tableaux is `2^{ℓ(μ)}` times the sum over
  those with unprimed diagonal. -/
theorem Qpoly_eq_two_pow_mul_Ppoly (n : ℕ) (μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) :
    Qpoly n μ.parts a = 2 ^ μ.len * Ppoly n μ.parts a := by
  have hμ := μ.get_strict
  have hpos := μ.get_pos
  -- the weight does not see the diagonal primes
  have hw : ∀ (T : Filling n μ.parts.length (fun i => μ.parts.get i))
      (s : Fin μ.parts.length → Bool), ∏ u, cellPoly a (setDiag T s) u = ∏ u, cellPoly a T u := by
    intro T s
    refine prod_congr rfl fun u _ => ?_
    unfold cellPoly
    rw [setDiag_pr]
    by_cases h0 : u.2.val = 0
    · have hc : content u + 1 = 1 := by simp [content, h0]
      simp only [hc, ha1, map_zero, add_zero, sub_zero, ite_self]
      rfl
    · simp only [h0, ↓reduceIte]
      rfl
  have hR : (2 : MvPolynomial (Fin n) R) ^ μ.len * Ppoly n μ.parts a =
      ∑ p ∈ SP.MSTPL n μ.parts ×ˢ (univ : Finset (Fin μ.parts.length → Bool)),
        ∏ u, cellPoly a p.1 u := by
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_sum]
    rfl
  rw [hR]
  unfold Qpoly
  refine sum_nbij' (fun T => (setDiag T (fun _ => false), fun i => T.pr ⟨i, ⟨0, hpos i⟩⟩))
    (fun p => setDiag p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [MSTL, mem_filter, mem_univ, true_and] at hT
    simp only [mem_product, MSTP, mem_filter, mem_univ, true_and, and_true]
    rw [isMSTP_iff]
    exact ⟨hT.setDiag hμ _, fun i h => by simp [setDiag_pr]⟩
  · intro p hp
    simp only [mem_product, MSTP, mem_filter, mem_univ, true_and, and_true] at hp
    simp only [MSTL, mem_filter, mem_univ, true_and]
    exact hp.toIsMST.setDiag hμ _
  · intro T _
    simp only [setDiag_setDiag]
    funext u
    obtain ⟨i, ⟨t, ht⟩⟩ := u
    simp only [setDiag]
    by_cases h0 : t = 0
    · subst h0
      rfl
    · simp [h0]
  · intro p hp
    simp only [mem_product, MSTP, mem_filter, mem_univ, true_and, and_true] at hp
    refine Prod.ext ?_ ?_
    · simp only [setDiag_setDiag]
      funext u
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      simp only [setDiag]
      by_cases h0 : t = 0
      · subst h0
        have := hp.diag i ht
        simp only [Filling.pr] at this
        simp [← this]
      · simp [h0]
    · funext i
      simp [setDiag_pr]
  · intro T _
    exact (hw T _).symm

/-- **(eq:tab), characteristic `0`.** The `P`-version of (I1), using `a_1 = 0` (diagonal cells
  contribute `x_{|T(u)|}` primed or not). Proved from `ivanov_Q_tab_cited`. -/
theorem eq_tab_charZero [CharZero R] (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (a : ℕ → R)
    (ha1 : a 1 = 0) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) (Ppoly n μ.parts a) =
      Psym n μ.parts a := by
  have h := ivanov_Q_tab_cited n μ hμ a ha1
  rw [Qpoly_eq_two_pow_mul_Ppoly n μ a ha1, map_mul, map_pow, map_ofNat] at h
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h

/-- **(eq:tab)** as originally formalized, for an arbitrary field. ⚠ This statement is
  **false in positive characteristic** (`Psym` contains `1/(n-ℓ)!`): for `R = ZMod 2`, `n = 3`,
  `μ = (1)` the left side is `x_1 + x_2 + x_3` and the right side is `0`. The paper works in
  characteristic `0`; the correct statement is `eq_tab_charZero` (proved). Nothing uses this
  declaration. Suggested fix: add `[CharZero R]`, i.e. replace it by `eq_tab_charZero`. -/
theorem eq_tab (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (a : ℕ → R) (ha1 : a 1 = 0) :
    algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) (Ppoly n μ.parts a) =
      Psym n μ.parts a := by
  sorry

/-! ## Symmetry of `P_{μ;a}` -/

/-- `Psym` is symmetric in `x_1, …, x_n`, by definition: permuting the variables permutes
  the summands. -/
theorem Psym_symm (n : ℕ) (l : List ℕ) (a : ℕ → R) (σ : Equiv.Perm (Fin n)) :
    IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (MvPolynomial (Fin n) R))
      (L := FractionRing (MvPolynomial (Fin n) R)) (renameEquiv R σ).toRingEquiv (Psym n l a) =
      Psym n l a := by
  set Φ := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (MvPolynomial (Fin n) R))
      (L := FractionRing (MvPolynomial (Fin n) R)) (renameEquiv R σ).toRingEquiv with hΦ
  have hx : ∀ i, Φ (algebraMap _ _ (X i : MvPolynomial (Fin n) R)) =
      algebraMap _ _ (X (σ i) : MvPolynomial (Fin n) R) := by
    intro i
    rw [hΦ, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp
  have hA : ∀ c : R, Φ (algebraMap _ _ (C c : MvPolynomial (Fin n) R)) =
      algebraMap _ _ (C c : MvPolynomial (Fin n) R) := by
    intro c
    rw [hΦ, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp
  simp only [Psym, facPow, map_mul, map_inv₀, map_natCast, map_sum, map_prod, map_sub, map_add,
    map_div₀, apply_dite Φ, apply_ite Φ, map_one, hx, hA]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun w => rfl)

section Diagonal

variable {n ℓ : ℕ} {μ : Fin ℓ → ℕ} {T : Filling n ℓ μ}

/-- The diagonal of a tableau in `MST_P` is strictly increasing. -/
theorem IsMSTP.diag_lt (hT : IsMSTP T) (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i)
    (i i' : Fin ℓ) (hi : i.val + 1 = i'.val) (h0 : 0 < μ i) (h0' : 0 < μ i') :
    T.absv ⟨i, ⟨0, h0⟩⟩ < T.absv ⟨i', ⟨0, h0'⟩⟩ := by
  have h1 : 1 < μ i := by
    have := hμ i i' (by rw [Fin.lt_def]; omega)
    omega
  have hr := hT.row_mono i 0 h1
  have hc := hT.col_mono i i' 1 0 h1 h0' hi (by omega)
  rw [Filling.cd_eq, Filling.cd_eq] at hr hc
  simp only [Nat.zero_add] at hr
  rw [hT.diag i h0, code_false_iv] at hr
  rw [hT.diag i' h0', code_false_iv] at hc
  have p1 := T.absv_pos ⟨i, ⟨0, h0⟩⟩
  have p2 := T.absv_pos ⟨i, ⟨1, h1⟩⟩
  have p3 := T.absv_pos ⟨i', ⟨0, h0'⟩⟩
  cases hq : T.pr ⟨i, ⟨1, h1⟩⟩ with
  | true =>
    rw [hq, code_true_iv] at hr hc
    omega
  | false =>
    rw [hq, code_false_iv] at hr hc
    have := hT.unprimed_col i i' 1 0 h1 h0' (by rw [Fin.lt_def]; omega) (by omega) hq
      (hT.diag i' h0')
    omega

theorem IsMSTP.diag_ge (hT : IsMSTP T) (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i)
    (hpos : ∀ i, 0 < μ i) : ∀ (k : ℕ) (hk : k < ℓ), k + 1 ≤ T.absv ⟨⟨k, hk⟩, ⟨0, hpos _⟩⟩ := by
  intro k
  induction k with
  | zero => intro hk; exact T.absv_pos _
  | succ k ih =>
    intro hk
    have := hT.diag_lt hμ ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl (hpos _) (hpos _)
    have := ih (by omega)
    omega

/-- `MST_P(μ, n)` is empty when `ℓ(μ) > n`. -/
theorem IsMSTP.len_le (hT : IsMSTP T) (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i)
    (hpos : ∀ i, 0 < μ i) : ℓ ≤ n := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · omega
  · have h1 := hT.diag_ge hμ hpos (ℓ - 1) (by omega)
    have h2 := (T ⟨⟨ℓ - 1, by omega⟩, ⟨0, hpos _⟩⟩).1.isLt
    simp only [Filling.absv] at h1
    omega

end Diagonal

open Classical in
theorem Ppoly_eq_zero_of_lt (n : ℕ) (μ : SP) (a : ℕ → R) (h : n < μ.len) :
    Ppoly n μ.parts a = 0 := by
  unfold Ppoly
  apply sum_eq_zero
  intro T hT
  simp only [MSTP, mem_filter, mem_univ, true_and] at hT
  have := hT.len_le μ.get_strict μ.get_pos
  unfold SP.len at h
  omega

/-- The cell weight over an arbitrary commutative ring (for base change). -/
noncomputable def cellPolyG {A : Type*} [CommRing A] {n ℓ : ℕ} {μ : Fin ℓ → ℕ} (a : ℕ → A)
    (T : Filling n ℓ μ) (u : Cell ℓ μ) : MvPolynomial (Fin n) A :=
  if T.pr u then X (T u).1 + C (a (content u + 1)) else X (T u).1 - C (a (content u + 1))

/-- `Ppoly` over an arbitrary commutative ring (for base change). -/
noncomputable def PpolyG {A : Type*} [CommRing A] (n : ℕ) (l : List ℕ) (a : ℕ → A) :
    MvPolynomial (Fin n) A :=
  ∑ T ∈ SP.MSTPL n l, ∏ u, cellPolyG a T u

theorem Ppoly_eq_PpolyG (n : ℕ) (l : List ℕ) (a : ℕ → R) : Ppoly n l a = PpolyG n l a := rfl

theorem map_PpolyG {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (l : List ℕ)
    (a : ℕ → A) : map f (PpolyG n l a) = PpolyG n l (fun k => f (a k)) := by
  unfold PpolyG
  rw [map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun u _ => ?_
  unfold cellPolyG
  split_ifs <;> simp

/-- Symmetry of `P_{μ;a}` in `x_1, …, x_n`: `Psym` is symmetric by definition, and `eq_tab`
  transports this to the tableau sum. As `eq_tab` needs characteristic `0`, the identity is
  first proved over `Frac ℤ[a_2, a_3, …]` and then specialized to `R`. -/
theorem ppoly_symm (n : ℕ) (μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) (σ : Equiv.Perm (Fin n)) :
    rename σ (Ppoly n μ.parts a) = Ppoly n μ.parts a := by
  by_cases hμ : μ.len ≤ n
  · let u : ℕ → MvPolynomial ℕ ℤ := fun k => if k = 1 then 0 else X k
    let ι := algebraMap (MvPolynomial ℕ ℤ) (FractionRing (MvPolynomial ℕ ℤ))
    have hK : rename σ (Ppoly n μ.parts (fun k => ι (u k))) =
        Ppoly n μ.parts (fun k => ι (u k)) := by
      have ha : (fun k => ι (u k)) 1 = 0 := by simp [u]
      apply IsFractionRing.injective (MvPolynomial (Fin n) (FractionRing (MvPolynomial ℕ ℤ)))
        (FractionRing (MvPolynomial (Fin n) (FractionRing (MvPolynomial ℕ ℤ))))
      have h1 := eq_tab_charZero (R := FractionRing (MvPolynomial ℕ ℤ)) n μ hμ
        (fun k => ι (u k)) ha
      have h2 := Psym_symm n μ.parts (fun k => ι (u k)) σ
      rw [← h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap] at h2
      exact h2
    have hS : rename σ (PpolyG n μ.parts u) = PpolyG n μ.parts u := by
      apply map_injective ι (IsFractionRing.injective _ _)
      rw [map_rename, map_PpolyG]
      exact hK
    have hφ : (fun k => (eval₂Hom (Int.castRingHom R) a) (u k)) = a := by
      funext k
      by_cases hk : k = 1
      · simp [u, hk, ha1]
      · simp [u, hk]
    have := congrArg (map (eval₂Hom (Int.castRingHom R) a)) hS
    rw [map_rename, map_PpolyG, hφ] at this
    exact this
  · rw [Ppoly_eq_zero_of_lt n μ a (by omega), map_zero]

/-! ## Dependence on `a`, and stability -/

/-- `P_{μ;a}` only involves `a_1, …, a_B` if all parts are `≤ B`. -/
theorem Ppoly_congr (n : ℕ) (l : List ℕ) (a a' : ℕ → R) (B : ℕ) (hl : ∀ p ∈ l, p ≤ B)
    (h : ∀ k, 1 ≤ k → k ≤ B → a k = a' k) : Ppoly n l a = Ppoly n l a' := by
  unfold Ppoly
  refine sum_congr rfl fun T _ => prod_congr rfl fun u _ => ?_
  have hu : content u + 1 ≤ B := by
    have h1 : u.2.val < l.get u.1 := u.2.isLt
    have h2 := hl _ (List.get_mem l u.1)
    simp only [content]
    omega
  unfold cellPoly
  rw [h _ (by omega) hu]

/-! ### Stability: a sign-reversing involution on the tableaux containing the last letter -/

section Stability

variable {n ℓ : ℕ} {μ : Fin ℓ → ℕ}

theorem code_le_iv (k : ℕ) (p : Bool) : code k p ≤ 2 * k := by
  cases p <;> simp [code]

theorem le_code_iv (k : ℕ) (p : Bool) : 2 * k - 1 ≤ code k p := by
  cases p <;> simp [code]

/-- Toggle the prime of one cell. -/
def togglePrime (T : Filling n ℓ μ) (u0 : Cell ℓ μ) : Filling n ℓ μ :=
  fun u => if u = u0 then ((T u).1, !(T u).2) else T u

theorem togglePrime_fst (T : Filling n ℓ μ) (u0 u : Cell ℓ μ) : (togglePrime T u0 u).1 = (T u).1 := by
  unfold togglePrime
  split_ifs <;> rfl

theorem togglePrime_absv (T : Filling n ℓ μ) (u0 u : Cell ℓ μ) :
    (togglePrime T u0).absv u = T.absv u := by
  simp [Filling.absv, togglePrime_fst]

theorem togglePrime_pr_self (T : Filling n ℓ μ) (u0 : Cell ℓ μ) :
    (togglePrime T u0).pr u0 = !T.pr u0 := by
  simp [Filling.pr, togglePrime]

theorem togglePrime_pr_ne (T : Filling n ℓ μ) {u0 u : Cell ℓ μ} (h : u ≠ u0) :
    (togglePrime T u0).pr u = T.pr u := by
  simp [Filling.pr, togglePrime, h]

theorem togglePrime_cd (T : Filling n ℓ μ) (u0 u : Cell ℓ μ) :
    (togglePrime T u0).cd u = code (T.absv u) ((togglePrime T u0).pr u) := by
  rw [Filling.cd_eq, togglePrime_absv]

theorem togglePrime_toggle (T : Filling n ℓ μ) (u0 : Cell ℓ μ) : togglePrime (togglePrime T u0) u0 = T := by
  funext u
  unfold togglePrime
  split_ifs <;> simp

theorem cell_ne_iv {i i' : Fin ℓ} {s t : ℕ} (hs : s < μ i') (ht : t < μ i)
    (h : ¬ (i' = i ∧ s = t)) : (⟨i', ⟨s, hs⟩⟩ : Cell ℓ μ) ≠ ⟨i, ⟨t, ht⟩⟩ := by
  intro e
  apply h
  have h1 := congrArg (fun c : Cell ℓ μ => c.1) e
  have h2 := congrArg (fun c : Cell ℓ μ => c.2.val) e
  exact ⟨h1, h2⟩

theorem strict_gap_iv (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i) (d : ℕ) :
    ∀ (i i' : Fin ℓ), i.val + d = i'.val → μ i' + d ≤ μ i := by
  induction d with
  | zero =>
    intro i i' h
    have : i = i' := Fin.ext (by omega)
    subst this
    exact le_refl _
  | succ d ih =>
    intro i i' h
    have hj : i.val + 1 < ℓ := by omega
    have h1 := ih ⟨i.val + 1, hj⟩ i' (by show i.val + 1 + d = i'.val; omega)
    have h2 := hμ i ⟨i.val + 1, hj⟩ (by rw [Fin.lt_def]; show i.val < i.val + 1; omega)
    omega

theorem Filling.absv_le_succ (T : Filling (n + 1) ℓ μ) (v : Cell ℓ μ) : T.absv v ≤ n + 1 := by
  have := (T v).1.isLt
  simp only [Filling.absv]
  omega

theorem Filling.absv_of_last (T : Filling (n + 1) ℓ μ) (v : Cell ℓ μ)
    (h : (T v).1 = Fin.last n) : T.absv v = n + 1 := by
  simp [Filling.absv, h]

theorem Filling.absv_of_ne_last (T : Filling (n + 1) ℓ μ) (v : Cell ℓ μ)
    (h : (T v).1 ≠ Fin.last n) : T.absv v ≤ n := by
  have h1 := (T v).1.isLt
  have h2 : (T v).1.val ≠ n := fun e => h (Fin.ext e)
  simp only [Filling.absv]
  omega

/-- A cell holding the last letter, off the diagonal, whose left neighbour and lower
  neighbour do not hold the last letter. Depends only on the absolute values. -/
def FreeAt (A : Cell ℓ μ → Fin (n + 1)) (u : Cell ℓ μ) : Prop :=
  A u = Fin.last n ∧ u.2.val ≠ 0 ∧
    (∀ v : Cell ℓ μ, v.1 = u.1 → v.2.val + 1 = u.2.val → A v ≠ Fin.last n) ∧
    (∀ v : Cell ℓ μ, v.1.val = u.1.val + 1 → v.2.val + 1 = u.2.val → A v ≠ Fin.last n)

/-- Toggling the prime of a free cell keeps a tableau in `MST_P`. -/
theorem IsMSTP.togglePrime {T : Filling (n + 1) ℓ μ} (hT : IsMSTP T)
    (hμ : ∀ i j : Fin ℓ, i < j → μ j < μ i) (u : Cell ℓ μ)
    (hf : FreeAt (fun v => (T v).1) u) : IsMSTP (togglePrime T u) := by
  obtain ⟨i, ⟨t, ht⟩⟩ := u
  obtain ⟨hmax, ht0, hleft, hbelow⟩ := hf
  simp only at hmax ht0 hleft hbelow
  have hM := hT.toIsMST
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i' s h
    rw [togglePrime_cd, togglePrime_cd]
    have hm := hT.row_mono i' s h
    rw [Filling.cd_eq, Filling.cd_eq] at hm
    by_cases hA : i' = i ∧ s + 1 = t
    · obtain ⟨rfl, rfl⟩ := hA
      have hl := T.absv_of_ne_last ⟨i', ⟨s, by omega⟩⟩ (hleft ⟨i', ⟨s, by omega⟩⟩ rfl rfl)
      have hAu := T.absv_of_last _ hmax
      have h1 := code_le_iv (T.absv ⟨i', ⟨s, by omega⟩⟩)
        ((ShiftedOOF.togglePrime T ⟨i', ⟨s + 1, ht⟩⟩).pr ⟨i', ⟨s, by omega⟩⟩)
      have h2 := le_code_iv (T.absv ⟨i', ⟨s + 1, ht⟩⟩)
        ((ShiftedOOF.togglePrime T ⟨i', ⟨s + 1, ht⟩⟩).pr ⟨i', ⟨s + 1, ht⟩⟩)
      omega
    · by_cases hB : i' = i ∧ s = t
      · obtain ⟨rfl, rfl⟩ := hB
        have hAu := T.absv_of_last _ hmax
        rw [togglePrime_pr_self, togglePrime_pr_ne T (cell_ne_iv h ht (by omega))]
        have hr := T.absv_le_succ ⟨i', ⟨s + 1, h⟩⟩
        have hpr := hT.primed_row i' s (s + 1) ht h (by omega)
        cases hp : T.pr ⟨i', ⟨s, ht⟩⟩ <;> cases hq : T.pr ⟨i', ⟨s + 1, h⟩⟩ <;>
          simp only [hp, hq, code_true_iv, code_false_iv, Bool.not_true, Bool.not_false] at hm ⊢ <;>
          first | omega | (have := hpr hp hq; omega)
      · rw [togglePrime_pr_ne T (cell_ne_iv _ ht hB), togglePrime_pr_ne T (cell_ne_iv h ht hA)]
        exact hm
  · intro i1 i2 s s' hs hs' h1 h2
    rw [togglePrime_cd, togglePrime_cd]
    have hm := hT.col_mono i1 i2 s s' hs hs' h1 h2
    rw [Filling.cd_eq, Filling.cd_eq] at hm
    by_cases hA : i2 = i ∧ s' = t
    · obtain ⟨rfl, rfl⟩ := hA
      have hAu := T.absv_of_last _ hmax
      have hne : ¬ (i1 = i2 ∧ s = s') := fun e => by
        have := congrArg Fin.val e.1
        omega
      rw [togglePrime_pr_self, togglePrime_pr_ne T (cell_ne_iv hs ht hne)]
      have hw := T.absv_le_succ ⟨i1, ⟨s, hs⟩⟩
      have hup := hT.unprimed_col i1 i2 s s' hs ht (by rw [Fin.lt_def]; omega) h2
      cases hp : T.pr ⟨i1, ⟨s, hs⟩⟩ <;> cases hq : T.pr ⟨i2, ⟨s', ht⟩⟩ <;>
        simp only [hp, hq, code_true_iv, code_false_iv, Bool.not_true, Bool.not_false] at hm ⊢ <;>
        first | omega | (have := hup hp hq; omega)
    · by_cases hB : i1 = i ∧ s = t
      · obtain ⟨rfl, rfl⟩ := hB
        exfalso
        have hAu := T.absv_of_last _ hmax
        have hl := T.absv_of_ne_last ⟨i2, ⟨s', hs'⟩⟩
          (hbelow ⟨i2, ⟨s', hs'⟩⟩ h1.symm (by show s' + 1 = s; omega))
        have a1 := le_code_iv (T.absv ⟨i1, ⟨s, hs⟩⟩) (T.pr ⟨i1, ⟨s, hs⟩⟩)
        have a2 := code_le_iv (T.absv ⟨i2, ⟨s', hs'⟩⟩) (T.pr ⟨i2, ⟨s', hs'⟩⟩)
        omega
      · rw [togglePrime_pr_ne T (cell_ne_iv hs ht hB), togglePrime_pr_ne T (cell_ne_iv hs' ht hA)]
        exact hm
  · intro i' s s' hs hs' hlt hp hp'
    rw [togglePrime_absv, togglePrime_absv]
    by_cases hA : i' = i ∧ s = t
    · obtain ⟨rfl, rfl⟩ := hA
      rw [togglePrime_pr_self] at hp
      rw [togglePrime_pr_ne T (cell_ne_iv hs' ht (by omega))] at hp'
      intro heq
      have hc := hM.cd_row_le i' s s' hs' hlt.le
      have hq : T.pr ⟨i', ⟨s, ht⟩⟩ = false := by simpa using hp
      rw [Filling.cd_eq, Filling.cd_eq, hp', code_true_iv, hq, code_false_iv] at hc
      have := T.absv_pos ⟨i', ⟨s, ht⟩⟩
      omega
    · by_cases hB : i' = i ∧ s' = t
      · obtain ⟨rfl, rfl⟩ := hB
        rw [togglePrime_pr_ne T (cell_ne_iv hs ht hA)] at hp
        intro heq
        have hAu := T.absv_of_last _ hmax
        have hc := hM.cd_row_le i' s (s' - 1) (by omega) (by omega)
        have hl := T.absv_of_ne_last ⟨i', ⟨s' - 1, by omega⟩⟩
          (hleft ⟨i', ⟨s' - 1, by omega⟩⟩ rfl (by show s' - 1 + 1 = s'; omega))
        rw [Filling.cd_eq, Filling.cd_eq, hp, code_true_iv] at hc
        have := code_le_iv (T.absv ⟨i', ⟨s' - 1, by omega⟩⟩) (T.pr ⟨i', ⟨s' - 1, by omega⟩⟩)
        omega
      · rw [togglePrime_pr_ne T (cell_ne_iv hs ht hA)] at hp
        rw [togglePrime_pr_ne T (cell_ne_iv hs' ht hB)] at hp'
        exact hT.primed_row i' s s' hs hs' hlt hp hp'
  · intro i1 i2 s s' hs hs' hlt h2 hp hp'
    rw [togglePrime_absv, togglePrime_absv]
    have hlt' : i1.val < i2.val := hlt
    by_cases hA : i1 = i ∧ s = t
    · obtain ⟨rfl, rfl⟩ := hA
      exfalso
      have hAu := T.absv_of_last _ hmax
      have hj : i1.val + 1 < ℓ := by omega
      have hgap := strict_gap_iv hμ (i2.val - (i1.val + 1)) ⟨i1.val + 1, hj⟩ i2
        (by show i1.val + 1 + (i2.val - (i1.val + 1)) = i2.val; omega)
      have hcell : s - 1 < μ ⟨i1.val + 1, hj⟩ := by omega
      have hl := T.absv_of_ne_last ⟨⟨i1.val + 1, hj⟩, ⟨s - 1, hcell⟩⟩
        (hbelow ⟨⟨i1.val + 1, hj⟩, ⟨s - 1, hcell⟩⟩ rfl (by show s - 1 + 1 = s; omega))
      have hc := hT.col_mono i1 ⟨i1.val + 1, hj⟩ s (s - 1) hs hcell rfl
        (by show i1.val + s = i1.val + 1 + (s - 1); omega)
      rw [Filling.cd_eq, Filling.cd_eq] at hc
      have a1 := le_code_iv (T.absv ⟨i1, ⟨s, hs⟩⟩) (T.pr ⟨i1, ⟨s, hs⟩⟩)
      have a2 := code_le_iv (T.absv ⟨⟨i1.val + 1, hj⟩, ⟨s - 1, hcell⟩⟩)
        (T.pr ⟨⟨i1.val + 1, hj⟩, ⟨s - 1, hcell⟩⟩)
      omega
    · by_cases hB : i2 = i ∧ s' = t
      · obtain ⟨rfl, rfl⟩ := hB
        rw [togglePrime_pr_ne T (cell_ne_iv hs ht hA)] at hp
        rw [togglePrime_pr_self] at hp'
        intro heq
        have hc := hM.cd_col_le hμ (i2.val - i1.val) i1 i2 s s' hs ht (by omega) (by omega)
        have hq : T.pr ⟨i2, ⟨s', ht⟩⟩ = true := by simpa using hp'
        rw [Filling.cd_eq, Filling.cd_eq, hp, code_false_iv, hq, code_true_iv] at hc
        have := T.absv_pos ⟨i1, ⟨s, hs⟩⟩
        omega
      · rw [togglePrime_pr_ne T (cell_ne_iv hs ht hA)] at hp
        rw [togglePrime_pr_ne T (cell_ne_iv hs' ht hB)] at hp'
        exact hT.unprimed_col i1 i2 s s' hs hs' hlt h2 hp hp'
  · intro i' h
    rw [togglePrime_pr_ne T (cell_ne_iv h ht (by omega))]
    exact hT.diag i' h

open Classical in
/-- A chosen free cell, if there is one; depends only on the absolute values. -/
noncomputable def selFree (A : Cell ℓ μ → Fin (n + 1)) : Option (Cell ℓ μ) :=
  if h : ∃ u, FreeAt A u then some (Classical.choose h) else none

theorem selFree_some {A : Cell ℓ μ → Fin (n + 1)} {u : Cell ℓ μ} (h : selFree A = some u) :
    FreeAt A u := by
  unfold selFree at h
  split_ifs at h with hex
  cases h
  exact Classical.choose_spec hex

theorem selFree_none {A : Cell ℓ μ → Fin (n + 1)} (h : selFree A = none) :
    ¬ ∃ u, FreeAt A u := by
  unfold selFree at h
  split_ifs at h with hex
  exact hex

/-- The involution: togglePrime the chosen free cell. -/
noncomputable def flipFree (T : Filling (n + 1) ℓ μ) : Filling (n + 1) ℓ μ :=
  match selFree (fun v => (T v).1) with
  | some u => togglePrime T u
  | none => T

theorem flipFree_some {T : Filling (n + 1) ℓ μ} {u : Cell ℓ μ}
    (h : selFree (fun v => (T v).1) = some u) : flipFree T = togglePrime T u := by
  simp [flipFree, h]

theorem flipFree_none {T : Filling (n + 1) ℓ μ} (h : selFree (fun v => (T v).1) = none) :
    flipFree T = T := by
  simp [flipFree, h]

theorem flipFree_flipFree (T : Filling (n + 1) ℓ μ) : flipFree (flipFree T) = T := by
  cases hs : selFree (fun v => (T v).1) with
  | none => rw [flipFree_none hs, flipFree_none hs]
  | some u =>
    rw [flipFree_some hs]
    have hpat : (fun v => (togglePrime T u v).1) = fun v => (T v).1 := by
      funext v
      exact togglePrime_fst T u v
    rw [flipFree_some (by rw [hpat]; exact hs), togglePrime_toggle]

/-- A tableau containing the last letter has a free cell or a diagonal cell holding it. -/
theorem exists_free_or_diag {T : Filling (n + 1) ℓ μ} (hex : ∃ u, (T u).1 = Fin.last n) :
    (∃ u, FreeAt (fun v => (T v).1) u) ∨ ∃ u : Cell ℓ μ, (T u).1 = Fin.last n ∧ u.2.val = 0 := by
  classical
  set S : Finset (Cell ℓ μ) := univ.filter fun u => (T u).1 = Fin.last n with hS
  have hne : S.Nonempty := by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, by simp [hS, hu]⟩
  obtain ⟨u1, hu1, hmax1⟩ := S.exists_max_image (fun u => u.1.val) hne
  set S' : Finset (Cell ℓ μ) := S.filter fun u => u.1 = u1.1 with hS'
  have hne' : S'.Nonempty := ⟨u1, by simp [hS', hu1]⟩
  obtain ⟨u0, hu0, hmin0⟩ := S'.exists_min_image (fun u => u.2.val) hne'
  have hu0S : u0 ∈ S := (mem_filter.mp hu0).1
  have hrow : u0.1 = u1.1 := (mem_filter.mp hu0).2
  have hlast : (T u0).1 = Fin.last n := by simpa [hS] using hu0S
  by_cases h0 : u0.2.val = 0
  · exact Or.inr ⟨u0, hlast, h0⟩
  · refine Or.inl ⟨u0, hlast, h0, ?_, ?_⟩
    · intro v hv1 hv2 hv
      have hvS' : v ∈ S' := by simp [hS', hS, hv, hv1, hrow]
      have := hmin0 v hvS'
      omega
    · intro v hv1 hv2 hv
      have hvS : v ∈ S := by simp [hS, hv]
      have := hmax1 v hvS
      have := congrArg Fin.val hrow
      omega

/-- Embedding of the fillings with letters `≤ n` into those with letters `≤ n + 1`. -/
def liftLetters (T : Filling n ℓ μ) : Filling (n + 1) ℓ μ := fun u => ((T u).1.castSucc, (T u).2)

theorem isMSTP_liftLetters (T : Filling n ℓ μ) : IsMSTP (liftLetters T) ↔ IsMSTP T :=
  ⟨fun h => ⟨h.row_mono, h.col_mono, h.primed_row, h.unprimed_col, h.diag⟩,
    fun h => ⟨h.row_mono, h.col_mono, h.primed_row, h.unprimed_col, h.diag⟩⟩

end Stability

open Classical in
/-- One step of stability: `P_{μ;a}(x_1, …, x_n, 0) = P_{μ;a}(x_1, …, x_n)` when `a_1 = 0`.
  Tableaux without the letter `n+1` give the right side; on the others, toggling the prime
  of a free cell changes the sign of the weight, and without a free cell a diagonal cell
  holds `n+1` and contributes the factor `0 - a_1 = 0`. -/
theorem ppoly_stable_succ (n : ℕ) (μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) (x : Fin n → R) :
    eval (Fin.snoc x 0 : Fin (n + 1) → R) (Ppoly (n + 1) μ.parts a) =
      eval x (Ppoly n μ.parts a) := by
  have hμ := μ.get_strict
  have hxl : (Fin.snoc x 0 : Fin (n + 1) → R) (Fin.last n) = 0 := Fin.snoc_last _ _
  have hxc : ∀ k : Fin n, (Fin.snoc x 0 : Fin (n + 1) → R) k.castSucc = x k :=
    fun k => Fin.snoc_castSucc _ _ _
  -- the weight of a cell holding the last letter
  have hwmax : ∀ (T : Filling (n + 1) μ.parts.length (fun i => μ.parts.get i))
      (u : Cell μ.parts.length (fun i => μ.parts.get i)), (T u).1 = Fin.last n →
      eval (Fin.snoc x 0 : Fin (n + 1) → R) (cellPoly a T u) =
        if T.pr u then a (content u + 1) else -a (content u + 1) := by
    intro T u hu
    unfold cellPoly
    split_ifs <;> simp [hu, hxl]
  unfold Ppoly
  rw [map_sum, map_sum]
  simp only [map_prod]
  rw [← sum_filter_add_sum_filter_not (SP.MSTPL (n + 1) μ.parts)
    (fun T => ∃ u, (T u).1 = Fin.last n)]
  have hB : ∑ T ∈ (SP.MSTPL (n + 1) μ.parts).filter (fun T => ∃ u, (T u).1 = Fin.last n),
      ∏ u, eval (Fin.snoc x 0 : Fin (n + 1) → R) (cellPoly a T u) = 0 := by
    -- no free cell: the weight vanishes
    have hzero : ∀ T ∈ (SP.MSTPL (n + 1) μ.parts).filter (fun T => ∃ u, (T u).1 = Fin.last n),
        selFree (fun v => (T v).1) = none →
        ∏ u, eval (Fin.snoc x 0 : Fin (n + 1) → R) (cellPoly a T u) = 0 := by
      intro T hT hs
      simp only [mem_filter, MSTP, mem_univ, true_and] at hT
      rcases exists_free_or_diag hT.2 with hfree | ⟨u, hu, hu0⟩
      · exact absurd hfree (selFree_none hs)
      · apply prod_eq_zero (mem_univ u)
        obtain ⟨i, ⟨t, ht⟩⟩ := u
        simp only at hu0
        subst hu0
        rw [hwmax T _ hu, hT.1.diag i ht]
        simp [content, ha1]
    apply sum_involution (fun T _ => flipFree T)
    · intro T hT
      cases hs : selFree (fun v => (T v).1) with
      | none => rw [flipFree_none hs, hzero T hT hs, add_zero]
      | some u =>
        rw [flipFree_some hs]
        have hu := (selFree_some hs).1
        simp only at hu
        rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ _ (mem_univ u)]
        have herase : ∏ v ∈ univ.erase u,
            eval (Fin.snoc x 0 : Fin (n + 1) → R) (cellPoly a (togglePrime T u) v) =
            ∏ v ∈ univ.erase u, eval (Fin.snoc x 0 : Fin (n + 1) → R) (cellPoly a T v) := by
          refine prod_congr rfl fun v hv => ?_
          have hvu : v ≠ u := (mem_erase.mp hv).1
          unfold cellPoly
          rw [togglePrime_pr_ne T hvu]
          simp [togglePrime, hvu]
        rw [herase, hwmax T u hu, hwmax (togglePrime T u) u (by rw [togglePrime_fst]; exact hu),
          togglePrime_pr_self]
        cases T.pr u <;> simp
    · intro T hT hne
      cases hs : selFree (fun v => (T v).1) with
      | none => exact absurd (hzero T hT hs) hne
      | some u =>
        rw [flipFree_some hs]
        intro e
        have := congrArg (fun S : Filling (n + 1) μ.parts.length (fun i => μ.parts.get i) =>
          (S u).2) e
        simp [togglePrime] at this
    · intro T hT
      cases hs : selFree (fun v => (T v).1) with
      | none => rw [flipFree_none hs]; exact hT
      | some u =>
        rw [flipFree_some hs]
        simp only [mem_filter, MSTP, mem_univ, true_and] at hT ⊢
        refine ⟨hT.1.togglePrime hμ u (selFree_some hs), ?_⟩
        obtain ⟨v, hv⟩ := hT.2
        exact ⟨v, by rw [togglePrime_fst]; exact hv⟩
    · intro T hT
      exact flipFree_flipFree T
  rw [hB, zero_add]
  symm
  refine sum_bij (fun T _ => liftLetters T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [MSTP, mem_filter, mem_univ, true_and] at hT ⊢
    refine ⟨(isMSTP_liftLetters T).mpr hT, ?_⟩
    rintro ⟨u, hu⟩
    have := congrArg Fin.val hu
    have h2 := (T u).1.isLt
    simp [liftLetters] at this
    omega
  · intro T₁ _ T₂ _ e
    funext u
    have h1 := congrFun e u
    simp only [liftLetters, Prod.mk.injEq] at h1
    exact Prod.ext (Fin.castSucc_injective _ h1.1) h1.2
  · intro T' hT'
    simp only [MSTP, mem_filter, mem_univ, true_and] at hT'
    have hlt : ∀ u, (T' u).1 ≠ Fin.last n := fun u hu => hT'.2 ⟨u, hu⟩
    have hl : liftLetters (fun u => (((T' u).1.castPred (hlt u)), (T' u).2)) = T' := by
      funext u
      simp [liftLetters]
    refine ⟨fun u => (((T' u).1.castPred (hlt u)), (T' u).2), ?_, hl⟩
    simp only [MSTP, mem_filter, mem_univ, true_and]
    rw [← isMSTP_liftLetters, hl]
    exact hT'.1
  · intro T _
    refine prod_congr rfl fun u _ => ?_
    unfold cellPoly
    have hp : (liftLetters T).pr u = T.pr u := rfl
    rw [hp]
    split_ifs <;> simp [liftLetters, hxc]

/-- **Stability** (`claims_AB.tex`, §1): `P_{μ;a}(x_1, …, x_n, 0, …, 0) = P_{μ;a}(x_1, …, x_n)`
  when `a_1 = 0`. -/
theorem ppoly_stable (n M : ℕ) (hnM : n ≤ M) (μ : SP) (a : ℕ → R) (ha1 : a 1 = 0)
    (x : Fin n → R) :
    eval (fun k : Fin M => if h : k.val < n then x ⟨k.val, h⟩ else 0) (Ppoly M μ.parts a) =
      eval x (Ppoly n μ.parts a) := by
  induction M, hnM using Nat.le_induction with
  | base =>
    congr 2
    funext k
    simp [k.isLt]
  | succ M hM ih =>
    rw [← ih, ← ppoly_stable_succ M μ a ha1]
    congr 2
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.snoc_last]
      simp only [Fin.val_last]
      rw [dif_neg (by omega)]
    · rw [Fin.snoc_castSucc]
      rfl

/-- 📚 **Cited: (I2)**, vanishing. V. N. Ivanov, *Interpolation analogues of Schur `Q`-functions*, Zap. Nauchn. Sem. POMI 307
  (2004), 99–119; arXiv:math/0305419, Thm 5.3:
  `P_{μ;a}(x(λ)) = 0` unless `μ ⊆ λ` (for pairwise distinct `a_j`, `a_1 = 0`). -/
theorem ivanov_vanish_cited (la μ : SP) (a : ℕ → R) (ha1 : a 1 = 0) (hinj : Function.Injective a)
    (hμ : ¬ μ.Subset la) :
    eval (xOf la a) (Ppoly la.len μ.parts a) = 0 := by
  sorry

/-- 📚 **Cited: (I2)**, diagonal value. V. N. Ivanov, *Interpolation analogues of Schur `Q`-functions*, Zap. Nauchn. Sem. POMI 307
  (2004), 99–119; arXiv:math/0305419, Thm 5.3:
  `P_{λ;a}(x(λ)) = H_a(λ)`. -/
theorem ivanov_diag_cited (la : SP) (a : ℕ → R) (ha1 : a 1 = 0) (hinj : Function.Injective a) :
    eval (xOf la a) (Ppoly la.len la.parts a) = Ha la a := by
  sorry

/-- 📚 **Cited: (I3)**, Pieri rule. V. N. Ivanov, *Interpolation analogues of Schur `Q`-functions*, Zap. Nauchn. Sem. POMI 307
  (2004), 99–119; arXiv:math/0305419, Thm 6.2:
  `P_{ν;a} (∑ x_i - ∑_{j ≤ ℓ(ν)} a_{ν_j+1}) = ∑_ρ P_{ρ;a}` over strict `ρ ⊃ ν`, `|ρ/ν| = 1`. -/
theorem ivanov_pieri_cited (n : ℕ) (ν : SP) (a : ℕ → R) (ha1 : a 1 = 0) :
    Ppoly n ν.parts a * (∑ i, X i - ∑ j ∈ range ν.len, C (a (ν.part j + 1))) =
      ∑ i ∈ range (ν.len + 1),
        if (bump ν.parts i).Pairwise (· > ·) then Ppoly n (bump ν.parts i) a else 0 := by
  sorry

/-- 📚 **Cited: (I4)**. V. N. Ivanov, *The dimension of skew shifted Young diagrams, and
  projective characters of the infinite symmetric group*, Zap. Nauchn. Sem. POMI 240 (1997),
  115–135; arXiv:math/0303169, Thm 1.6; and V. N. Ivanov, *Interpolation analogues of Schur `Q`-functions*, Zap. Nauchn. Sem. POMI 307
  (2004), 99–119; arXiv:math/0305419, Thm 7.4:
  `g^{λ/μ} = g^λ P^*_μ(λ_1, …, λ_n) / (N)_m`. -/
theorem ivanov_I4_cited (la μ : SP) (h : μ.Subset la) :
    (SP.g la μ : ℚ) =
      SP.g la SP.empty * eval (fun k : Fin la.len => (la.part k : ℚ)) (Ppoly la.len μ.parts astar) /
        la.size.descFactorial μ.size := by
  sorry

/-- 📚 **Cited.** The formula for `g^λ` of Schur and Thrall: I. G. Macdonald, *Symmetric
  Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995, Ch. III, §8, Ex. 12
  (R. M. Thrall, *A combinatorial problem*, Michigan Math. J. 1 (1952), 81–88). -/
theorem g_formula_cited (la : SP) :
    (SP.g la SP.empty : ℚ) =
      la.size.factorial / (∏ k ∈ range la.len, ((la.part k).factorial : ℚ)) *
        ∏ i ∈ range la.len, ∏ j ∈ range la.len,
          if i < j then ((la.part i : ℚ) - la.part j) / ((la.part i : ℚ) + la.part j) else 1 := by
  sorry

/-! ## Connector: Theorem A from (I1), symmetry and (I4) -/

/-- **Theorem A (shifted Okounkov–Olshanski formula).** Depends only on `theorem_A`
  (proved), `ppoly_symm` (proved from `ivanov_Q_tab_cited`) and the cited `ivanov_I4_cited`. -/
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
  · rw [ivanov_I4_cited la μ h]
    congr 3

end ShiftedOOF
