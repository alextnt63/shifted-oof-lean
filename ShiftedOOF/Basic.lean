import Mathlib
import ShiftedOOF.TheoremA

set_option linter.style.header false

/-!
# Shared definitions for the whole note

Every later file uses only these objects, so that statements proved separately fit together.

## Coordinates (fixed once and for all)
* A strict partition is `SP`: a strictly decreasing list of positive parts. Rows are 0-based:
  `λ.part i = λ_{i+1}`.
* A cell is `(i, t) : ℕ × ℕ` = (row, content), 0-based row. Paper coordinates: `(i+1, i+1+t)`.
  Right neighbour: `(i, t+1)`. Cell below in the same column: `(i+1, t-1)`.
  An excited (diagonal) move `(i,t) ↦ (i+1,t)` keeps the content.
* Fillings and tableaux come from `TheoremA.lean`: a shape is a list `l` of parts, used as
  `Fin l.length → ℕ` via `l.get`.
-/

namespace ShiftedOOF

open Finset

/-! ## Strict partitions -/

/-- A strict partition `λ_1 > λ_2 > ⋯ > λ_n > 0`. -/
@[ext] structure SP where
  parts : List ℕ
  strict : parts.Pairwise (· > ·)
  pos : ∀ p ∈ parts, 0 < p

namespace SP

/-- `ℓ(λ)`. -/
def len (la : SP) : ℕ := la.parts.length
/-- `λ_{i+1}` (0-based), `0` beyond the length. -/
def part (la : SP) (i : ℕ) : ℕ := la.parts.getD i 0
/-- `|λ|`. -/
def size (la : SP) : ℕ := la.parts.sum

/-- The empty partition. -/
def empty : SP := ⟨[], List.Pairwise.nil, by simp⟩

/-- `μ ⊆ λ`. -/
def Subset (μ la : SP) : Prop := μ.len ≤ la.len ∧ ∀ i, μ.part i ≤ la.part i

/-- `f_c = #{r : λ_r > c}`. -/
def f (la : SP) (c : ℕ) : ℕ := ((range la.len).filter fun k => c < la.part k).card

/-- Conjugate column lengths `la_j = f_{j-1}` (1-based `j`). -/
def conj (la : SP) (j : ℕ) : ℕ := la.f (j - 1)

/-- `λ^{(s)} = (λ_1, …, λ_s)`. -/
def trunc (la : SP) (s : ℕ) : SP :=
  ⟨la.parts.take s, List.Pairwise.sublist (List.take_sublist _ _) la.strict,
    fun p hp => la.pos p (List.mem_of_mem_take hp)⟩

theorem getElem_lt {la : SP} {i j : ℕ} (hij : i < j) (hj : j < la.len) :
    la.parts[j] < la.parts[i]'(by unfold len at hj; omega) :=
  List.pairwise_iff_getElem.mp la.strict i j (by unfold len at hj; omega) hj hij

/-- `λ` as the 1-based strictly decreasing function used by `RowLemma`/`TheoremA`. -/
def toStrictPart (la : SP) : StrictPart la.len where
  lam i := la.part (i - 1)
  strict i j hi hij hj := by
    have hj' : j - 1 < la.len := by omega
    have h := getElem_lt (la := la) (i := i - 1) (j := j - 1) (by omega) hj'
    simp only [part, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by unfold len at hj'; omega),
      List.getElem?_eq_getElem (by unfold len at hj'; omega)]
    simpa using h
  pos i hi hn := by
    have : i - 1 < la.parts.length := by unfold len at hn; omega
    simp only [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact la.pos _ (List.getElem_mem this)

/-- The staircase `δ_m = (m, m-1, …, 1)`. -/
def staircase (m : ℕ) : SP :=
  ⟨(List.range' 1 m).reverse,
    by
      rw [List.pairwise_reverse]
      exact (List.pairwise_lt_range' (s := 1) (n := m)).imp (fun h => h),
    by intro p hp; simp at hp; omega⟩

/-- The truncated staircase `δ_m^{(s)} = (m, …, m-s+1)`. -/
def truncStaircase (m s : ℕ) : SP := (staircase m).trunc s

/-! ## Cells -/

/-- Cells `(i, t)` (row, content) of the shifted diagram of `λ`. -/
def cells (la : SP) : Finset (ℕ × ℕ) :=
  (range la.len ×ˢ range (la.part 0)).filter fun u => u.2 < la.part u.1

/-- Cells of the skew shifted shape `λ/μ`. -/
def skewCells (la μ : SP) : Finset (ℕ × ℕ) :=
  (cells la).filter fun u => μ.part u.1 ≤ u.2

/-- The shifted hook `H_u` of `u = (i, t)`: `u`, the cells to its right, the cells below it
  in its column, and, if the column reaches the diagonal cell `(j, j)` (paper coordinates,
  `j = i + 1 + t`), all cells of row `j + 1` (0-based row `j`). -/
def hookCells (la : SP) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  let j := u.1 + 1 + u.2
  (cells la).filter fun v =>
    (v.1 = u.1 ∧ u.2 ≤ v.2) ∨ (u.1 < v.1 ∧ v.1 + 1 + v.2 = j) ∨ (j ≤ la.len ∧ v.1 = j)

/-! ## Standard shifted tableaux -/

/-- Standard shifted tableaux of shape `λ/μ`: bijective labellings of the cells by
  `0, …, N-1` increasing along rows and down columns. -/
def IsSYT (la μ : SP) (T : skewCells la μ → Fin (skewCells la μ).card) : Prop :=
  Function.Bijective T ∧
    (∀ u v : skewCells la μ, v.1.1 = u.1.1 → v.1.2 = u.1.2 + 1 → T u < T v) ∧
    (∀ u v : skewCells la μ, v.1.1 = u.1.1 + 1 → v.1.2 + 1 = u.1.2 → T u < T v)

open Classical in
/-- The set `SYT(λ/μ)`. -/
noncomputable def SYT (la μ : SP) : Finset (skewCells la μ → Fin (skewCells la μ).card) :=
  univ.filter (IsSYT la μ)

/-- `g^{λ/μ}`. -/
noncomputable def g (la μ : SP) : ℕ := (SYT la μ).card

/-! ## Marked shifted tableaux on list shapes -/

/-- `MST_P(l, n)` for a list shape `l`. -/
noncomputable abbrev MSTPL (n : ℕ) (l : List ℕ) := MSTP n l.length (fun i => l.get i)

/-- `SOOT(λ/l)` for a list shape `l` (letters `1..ℓ(λ)`). -/
noncomputable abbrev SOOTL (la : SP) (l : List ℕ) :=
  SOOT la.toStrictPart.lam la.len l.length (fun i => l.get i)

/-- `|SOOT(λ/μ)|`. -/
noncomputable def sootCard (la μ : SP) : ℕ := (SOOTL la μ.parts).card

/-- `R_a(λ) = |SOOT(λ/(a))|`, with `R_0 = 1`. -/
noncomputable def R (la : SP) (a : ℕ) : ℕ := if a = 0 then 1 else (SOOTL la [a]).card

/-- `T_{a,b}(λ) = |SOOT(λ/(a,b))|`, with `T_{a,0} = R_a`. -/
noncomputable def T (la : SP) (a b : ℕ) : ℕ := if b = 0 then R la a else (SOOTL la [a, b]).card

end SP

/-! ## Pfaffians -/

/-- Pfaffian of the (upper-triangular data of a) skew matrix `A` on the index list `l`,
  by expansion along the first index:
  `Pf(a :: l) = ∑_j (-1)^j A a l_j · Pf(l without l_j)`. Only `A i j` with `i` before `j`
  in `l` is used, matching the paper's notation `Pf[A_{ij}]_{i<j}`. -/
def pf {R : Type*} [CommRing R] (A : ℕ → ℕ → R) : List ℕ → R
  | [] => 1
  | [_] => 0
  | a :: b :: rest =>
    ∑ j : Fin (b :: rest).length,
      (-1) ^ (j : ℕ) * A a ((b :: rest).get j) * pf A ((b :: rest).eraseIdx j)
termination_by l => l.length
decreasing_by simp only [List.length_eraseIdx, List.length_cons]; split <;> omega

/-- Pad a list of parts with a `0` if its length is odd (`μ_{ℓ+1} = 0`). -/
def padEven (l : List ℕ) : List ℕ := if l.length % 2 = 1 then l ++ [0] else l

/-- The Schur-type Pfaffian `Pf[E(μ_i, μ_j)]_{i<j≤ℓ'}` of a function `E` of two parts. -/
def pfParts {R : Type*} [CommRing R] (E : ℕ → ℕ → R) (l : List ℕ) : R :=
  let p := padEven l
  pf (fun i j => E (p.getD i 0) (p.getD j 0)) (List.range p.length)

end ShiftedOOF
