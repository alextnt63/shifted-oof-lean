import ShiftedOOF.Basic

set_option linter.style.header false

/-!
# Algorithms on words and tableaux (§7–§8 of the note)

Concrete, computable definitions, ported from the Python scripts that the note's checks use
(`mixed_insertion_test.py`, `evacuation_test.py`):

* standardization of words, row reading words, reverse-complement `w̄`;
* Haiman's shifted mixed insertion `P_mix`, `Q_mix` (Def. 6.7), via standardization;
* ordinary Schensted row insertion `P_RSK`, `Q_RSK`;
* ordinary evacuation `evac_A`, via Schützenberger's characterization
  `evac_A(P_RSK(w)) = P_RSK(w̄)` applied to the row reading word;
* shifted jeu de taquin rectification of standard skew shifted tableaux;
* Worley's shifted evacuation `E` (Rodrigues §2.2), with canonical destandardization.

Each recursion carries an explicit `fuel` bound that is never reached (it exceeds the number of
cells involved); the bounds are stated at each definition.

Tableaux here are lists of rows. A shifted tableau `STab` has row `i` (0-based) starting in
column `i`; entries are marked letters `(k, primed)`.
-/

namespace ShiftedOOF

/-- A marked letter `(k, p)`: `k'` if `p`, else `k`. -/
abbrev ML := ℕ × Bool

/-- A shifted tableau as a list of rows; row `i` starts in column `i`. -/
abbrev STab := List (List ML)

/-- An ordinary (left-justified) tableau of natural numbers. -/
abbrev OTab := List (List ℕ)

/-! ## Words -/

/-- Standardization: equal letters are numbered from left to right; labels `1..L`. -/
def standardize (w : List ℕ) : List ℕ :=
  (List.range w.length).map fun k =>
    1 + ((List.range w.length).filter fun j =>
      w.getD j 0 < w.getD k 0 ∨ (w.getD j 0 = w.getD k 0 ∧ j < k)).length

/-- Row reading word: rows from bottom to top, each left to right. -/
def readingWord (rows : List (List ℕ)) : List ℕ := rows.reverse.flatten

/-- Reverse-complement `x ↦ n + 1 - x`, read backwards. -/
def revComp (n : ℕ) (w : List ℕ) : List ℕ := (w.map fun x => n + 1 - x).reverse

/-- Shape (row lengths) of a tableau. -/
def shapeOf {α : Type*} (P : List (List α)) : List ℕ := P.map List.length

/-! ## Shifted mixed insertion (Haiman, Def. 6.7) on permutations -/

/-- Entry of a shifted tableau at row `r`, column `c`. -/
def getE (P : STab) (r c : ℕ) : ML := (P.getD r []).getD (c - r) (0, false)

/-- Rows meeting column `c`. -/
def colRows (P : STab) (c : ℕ) : List ℕ :=
  (List.range P.length).filter fun r => r ≤ c ∧ c < r + (P.getD r []).length

/-- Append `v` at the end of row `r` (a new row if `r = P.length`). -/
def appendAt {α : Type*} (P : List (List α)) (r : ℕ) (v : α) : List (List α) :=
  if r < P.length then P.set r (P.getD r [] ++ [v]) else P ++ [[v]]

/-- Insertion mode. -/
inductive Mode | row | col

/-- One mixed insertion, following the note: unprimed letters are row-inserted, primed letters
  column-inserted; an unprimed letter bumped out of a diagonal cell becomes primed and goes to
  the next column. Returns the new tableau and the row of the new cell. Fuel: the route visits
  each row and column at most once, so `rows + columns + 2` steps suffice. -/
def mixedInsertAux : ℕ → STab → ML → Mode → ℕ → STab × ℕ
  | 0, P, _, _, _ => (P, 0)
  | fuel + 1, P, val, .row, i =>
    if P.length ≤ i then (P ++ [[val]], i) else
    let row := P.getD i []
    match row.findIdx? (fun y => decide (val.1 < y.1)) with
    | none => (P.set i (row ++ [val]), i)
    | some pos =>
      let y := row.getD pos (0, false)
      let P' := P.set i (row.set pos val)
      if !y.2 && pos == 0 then mixedInsertAux fuel P' (y.1, true) .col (i + 1)
      else if !y.2 then mixedInsertAux fuel P' y .row (i + 1)
      else mixedInsertAux fuel P' y .col (i + pos + 1)
  | fuel + 1, P, val, .col, c =>
    let rs := colRows P c
    match (rs.filter fun r => decide (val.1 < (getE P r c).1)).head? with
    | none =>
      let rNew := match rs.getLast? with
        | some r => r + 1
        | none => 0
      (appendAt P rNew val, rNew)
    | some r =>
      let z := getE P r c
      let P' := P.set r ((P.getD r []).set (c - r) val)
      if z.2 then mixedInsertAux fuel P' z .col (c + 1)
      else mixedInsertAux fuel P' z .row (r + 1)

/-- Mixed insertion of a permutation word: `(P, Q)` with `Q` the standard recording tableau
  (rows of labels `1..L`; each new cell is at the end of its row). -/
def mixedPQ (w : List ℕ) : STab × OTab :=
  w.zipIdx.foldl (fun (PQ : STab × OTab) (xt : ℕ × ℕ) =>
    let r := mixedInsertAux (4 * w.length + 4) PQ.1 (xt.1, false) .row 0
    (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) ([], [])

/-- `P_mix(u)` for a word with repeated letters: insert `st(u)`, then put the letters back
  (Haiman, Prop. 3.2). -/
def Pmix (u : List ℕ) : STab :=
  let s := standardize u
  (mixedPQ s).1.map fun row => row.map fun e => (u.getD (s.idxOf e.1) 0, e.2)

/-- `Q_mix(u)`: the standard recording tableau of `st(u)`. -/
def Qmix (u : List ℕ) : OTab := (mixedPQ (standardize u)).2

/-! ## Ordinary Schensted insertion -/

/-- Row insertion of `x`: bump the leftmost entry `> x`. Returns the tableau and the row of the
  new cell. -/
def rskInsert : OTab → ℕ → OTab × ℕ
  | [], x => ([[x]], 0)
  | row :: rest, x =>
    match row.findIdx? (fun y => decide (x < y)) with
    | none => ((row ++ [x]) :: rest, 0)
    | some p =>
      let r := rskInsert rest (row.getD p 0)
      ((row.set p x) :: r.1, r.2 + 1)

/-- `(P_RSK(w), Q_RSK(w))`. -/
def rskPQ (w : List ℕ) : OTab × OTab :=
  w.zipIdx.foldl (fun (PQ : OTab × OTab) (xt : ℕ × ℕ) =>
    let r := rskInsert PQ.1 xt.1
    (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) ([], [])

/-- `P_RSK(w)`. -/
def Prsk (w : List ℕ) : OTab := (rskPQ w).1
/-- `Q_RSK(w)`. -/
def Qrsk (w : List ℕ) : OTab := (rskPQ w).2

/-- Ordinary evacuation of a semistandard tableau with entries in `[n]`, via Schützenberger:
  `evac_A(Y) = P_RSK(w̄(Y))` with `w(Y)` the row reading word. -/
def evacA (n : ℕ) (Y : OTab) : OTab := Prsk (revComp n (readingWord Y))

/-! ## Special tableaux -/

/-- Partial sums `M_i = μ_1 + ⋯ + μ_i`. -/
def partialSum (μ : List ℕ) (i : ℕ) : ℕ := (μ.take i).sum

/-- The row-superstandard tableau: row `i` holds `M_{i-1}+1, …, M_i`. As rows of labels this is
  both `U_μ` (shifted position) and `U^o_μ` (left-justified). -/
def superstandard (μ : List ℕ) : OTab :=
  (List.range μ.length).map fun i => (List.range (μ.getD i 0)).map fun t => partialSum μ i + t + 1

/-- Class `C_1(μ)`: `w = B_1 ⋯ B_ℓ` with increasing blocks and
  `b^{(i+1)}_t < b^{(i)}_{t + μ_i - μ_{i+1}}` (1-based `t`). -/
def IsC1 (μ : List ℕ) (w : List ℕ) : Prop :=
  w.length = μ.sum ∧
  (∀ i < μ.length, ∀ t, t + 1 < μ.getD i 0 →
    w.getD (partialSum μ i + t) 0 < w.getD (partialSum μ i + t + 1) 0) ∧
  (∀ i, i + 1 < μ.length → ∀ t, 1 ≤ t → t ≤ μ.getD (i + 1) 0 →
    w.getD (partialSum μ (i + 1) + t - 1) 0 <
      w.getD (partialSum μ i + t + μ.getD i 0 - μ.getD (i + 1) 0 - 1) 0)

/-! ## Shifted jeu de taquin and shifted evacuation -/

/-- A labelled set of cells `(row, column)`. -/
abbrev LTab := List ((ℕ × ℕ) × ℕ)

/-- Label at a cell. -/
def lk (L : LTab) (c : ℕ × ℕ) : Option ℕ := (L.find? fun e => e.1 == c).map (·.2)

/-- Remove a cell. -/
def eraseCell (L : LTab) (c : ℕ × ℕ) : LTab := L.filter fun e => e.1 != c

/-- One shifted jeu de taquin slide into the hole `(i, j)`. Fuel: each step moves the hole
  right or down inside the diagram. -/
def slide : ℕ → LTab → ℕ × ℕ → LTab
  | 0, L, _ => L
  | f + 1, L, (i, j) =>
    let r := lk L (i, j + 1)
    let d := if i + 1 ≤ j then lk L (i + 1, j) else none
    match r, d with
    | none, none => L
    | some a, none => slide f (((i, j), a) :: eraseCell L (i, j + 1)) (i, j + 1)
    | none, some b => slide f (((i, j), b) :: eraseCell L (i + 1, j)) (i + 1, j)
    | some a, some b =>
      if a < b then slide f (((i, j), a) :: eraseCell L (i, j + 1)) (i, j + 1)
      else slide f (((i, j), b) :: eraseCell L (i + 1, j)) (i + 1, j)

/-- Rectification: slide into inner corners until no inner cells remain. -/
def rectify : ℕ → LTab → List (ℕ × ℕ) → LTab
  | 0, L, _ => L
  | f + 1, L, inner =>
    match inner.find? (fun x => !(inner.contains (x.1, x.2 + 1)) && !(inner.contains (x.1 + 1, x.2))) with
    | none => L
    | some c => rectify f (slide (2 * L.length + 2 * inner.length + 2) L c) (inner.erase c)

/-- Cells of a shifted tableau with their entries, `(row, column)` coordinates. -/
def cellsOf (T : STab) : List ((ℕ × ℕ) × ML) :=
  (List.range T.length).flatMap fun i =>
    ((T.getD i []).zipIdx).map fun e => ((i, i + e.2), e.1)

/-- Reading order position: rows bottom to top, each left to right. -/
def readPos (cs : List (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  (cs.filter fun d => d.1 > c.1 ∨ (d.1 = c.1 ∧ d.2 < c.2)).length

/-- Code of a marked letter: `k' ↦ 2k-1`, `k ↦ 2k`. -/
def mcode (e : ML) : ℕ := code e.1 e.2

/-- Standardization of a marked tableau: by value; ties: unprimed in reading order, primed in
  reverse reading order. Returns labels `1..M`. -/
def stdMarked (T : List ((ℕ × ℕ) × ML)) : LTab :=
  let cs := T.map (·.1)
  T.map fun e =>
    (e.1, 1 + (T.filter fun f =>
      mcode f.2 < mcode e.2 ∨
        (mcode f.2 = mcode e.2 ∧
          (if e.2.2 then readPos cs f.1 > readPos cs e.1 else readPos cs f.1 < readPos cs e.1))).length)

/-- Rows of a normal-shape labelled tableau. -/
def rowsOf {α : Type*} (L : List ((ℕ × ℕ) × α)) (nrows : ℕ) : List (List α) :=
  (List.range nrows).map fun i =>
    ((L.filter fun e => e.1.1 = i).mergeSort (fun a b => a.1.2 ≤ b.1.2)).map (·.2)

/-- Worley's shifted evacuation `E(T)` of `T ∈ MST_P(μ, n)` (Rodrigues §2.2):
  reflect in the anti-diagonal of `δ_{μ_1}` with `k ↦ (n+1-k)'`, `k' ↦ n+1-k`, rectify the
  standardization by shifted jeu de taquin, and write the result in canonical form (in each
  letter block, cells with label below that of the block's first cell in reading order are
  primed). -/
def shiftedEvac (n : ℕ) (T : STab) : STab :=
  let m := (T.getD 0 []).length
  let star : List ((ℕ × ℕ) × ML) := (cellsOf T).map fun e =>
    ((m - 1 - e.1.2, m - 1 - e.1.1), (n + 1 - e.2.1, !e.2.2))
  let lab := stdMarked star
  let letterOf : ℕ → ℕ := fun l =>
    match (lab.zip star).find? (fun p => p.1.2 == l) with
    | some p => p.2.2.1
    | none => 0
  let inner := ((List.range m).flatMap fun a => (List.range m).filterMap fun b =>
    if a ≤ b ∧ (star.find? fun e => e.1 == (a, b)).isNone then some (a, b) else none)
  let R := rectify (inner.length + 1) lab inner
  let cs := R.map (·.1)
  let marked : List ((ℕ × ℕ) × ML) := R.map fun e =>
    let k := letterOf e.2
    let block := R.filter fun f => letterOf f.2 == k
    let first := block.foldl (fun acc f =>
      if readPos cs f.1 < readPos cs acc.1 then f else acc) e
    (e.1, (k, decide (e.2 < first.2)))
  rowsOf marked T.length

/-- `T` is canonical: every first occurrence (in reading order) of a letter is unprimed. -/
def IsCanonical (T : STab) : Prop :=
  let cs := cellsOf T
  ∀ e ∈ cs, (∀ f ∈ cs, f.2.1 = e.2.1 → readPos (cs.map (·.1)) e.1 ≤ readPos (cs.map (·.1)) f.1) →
    e.2.2 = false

end ShiftedOOF
