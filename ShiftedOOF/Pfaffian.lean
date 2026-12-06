import ShiftedOOF.Basic
import ShiftedOOF.PfaffianAlg

set_option linter.style.header false

/-!
# §5. The number of terms is a Pfaffian

Theorem 7 (content-weighted Schur Pfaffian), Corollary 8, the lattice-path model
(Lemmas 9–11), the remark on explicit entries, and Proposition 12.

A *content weight* is `w : ℕ → Bool → ℕ → R`, `w k p c` = weight of the letter `k` (`k'` if
`p`) in a cell of content `c`; letters are `1..n`.
-/

namespace ShiftedOOF

open Finset

variable {R : Type*} [CommRing R]

/-- `W_ν(w) = ∑_{T ∈ MST_P(ν, n)} ∏_u w(T(u), c(u))`. -/
noncomputable def W (n : ℕ) (l : List ℕ) (w : ℕ → Bool → ℕ → R) : R :=
  ∑ T ∈ SP.MSTPL n l, ∏ u, w (T.absv u) (T.pr u) (content u)

/-- The entries `W_{(a,b)}`, with `W_{(a,0)} := W_{(a)}`. -/
noncomputable def W2 (n : ℕ) (w : ℕ → Bool → ℕ → R) (a b : ℕ) : R :=
  if b = 0 then W n [a] w else W n [a, b] w

/-- The flag weight of Corollary 8: `w(v, c) = 1` if `λ_{n+1-|v|} > c`, else `0`. -/
def flagWeight (la : SP) (k : ℕ) (_p : Bool) (c : ℕ) : ℤ :=
  if c < la.toStrictPart.lam (la.len + 1 - k) then 1 else 0

/-- `W_ν(flag) = |SOOT(λ/ν)|` (uses `flag_remark`). -/
theorem W_flag_eq_soot (la : SP) (l : List ℕ) :
    W la.len l (flagWeight la) = ((SP.SOOTL la l).card : ℤ) := by
  classical
  unfold W SP.SOOTL SOOT
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro T hT
  simp only [flagWeight]
  rw [Finset.prod_boole]
  have hT' : IsMSTP T := by
    simpa [SP.MSTPL, MSTP] using hT
  have key : (∀ u, content u < la.toStrictPart.lam (la.len + 1 - T.absv u)) ↔
      (∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u) := by
    have hr : ∀ u, la.len + 1 - T.absv u = T.r u := by
      intro u; simp only [Filling.absv, Filling.r]; omega
    constructor
    · intro h u _
      have := h u; rw [hr] at this; omega
    · intro h u
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      have hall := flag_remark la.toStrictPart (rowOf T hT' i) (fun t' ht' hp => by
        rw [rowOf_primed T hT' i t' ht'] at hp
        rw [gval_rowOf la.toStrictPart T hT' i t' ht']
        exact h _ hp) t ht
      rw [gval_rowOf la.toStrictPart T hT' i t ht] at hall
      rw [hr]
      simp only [content]
      omega
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp fun u => h1 u (Finset.mem_univ u)) h2
  · exact absurd (fun u _ => key.mpr h2 u) h1
  · rfl

/-- The empty one-row shape `[0]` has exactly one (empty) tableau. -/
theorem soot_zero_card (la : SP) : (SP.SOOTL la [0]).card = 1 := by
  classical
  have hz : ∀ i : Fin [0].length, [0].get i = 0 := by intro i; fin_cases i; rfl
  have hempty : IsEmpty (Cell [0].length (fun i => [0].get i)) := by
    constructor
    rintro ⟨i, t⟩
    have := t.isLt
    simp only [hz] at this
    omega
  have hall : ∀ T : Filling la.len [0].length (fun i => [0].get i), T ∈ SP.SOOTL la [0] := by
    intro T
    simp only [SP.SOOTL, SOOT, MSTP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun i t h => ?_, fun i i' t t' ht ht' _ _ => ?_, fun i t t' ht ht' _ _ _ => ?_,
      fun i i' t t' ht ht' _ _ _ _ => ?_, fun i h => ?_⟩, fun u => (hempty.false u).elim⟩
    · have := hz i; omega
    · have := hz i; omega
    · have := hz i; omega
    · have := hz i; omega
    · have := hz i; omega
  have : SP.SOOTL la [0] = univ := Finset.eq_univ_of_forall hall
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_eq_zero_iff.mpr hempty, pow_zero]

/-! ## The lattice-path model `Γ_n` -/

/-- Steps of `Γ_n`: `H : (c,y) → (c+1,y)`, `D : (c,y) → (c+1,y+1)` (paper: `(c,y-1) → (c+1,y)`),
  `V : (c,y) → (c,y+1)`. -/
inductive Step | H | D | V
  deriving DecidableEq

/-- One step from `(c, y)`, if allowed in `Γ_n`. -/
def Step.next (n : ℕ) : Step → ℕ × ℕ → Option (ℕ × ℕ)
  | .H, (c, y) => some (c + 1, y)
  | .D, (c, y) => if 1 ≤ c ∧ 1 ≤ y ∧ y + 1 ≤ n then some (c + 1, y + 1) else none
  | .V, (c, y) => if 1 ≤ c ∧ y + 1 ≤ n then some (c, y + 1) else none

/-- Endpoint of a step sequence, if every step is allowed. -/
def run (n : ℕ) : ℕ × ℕ → List Step → Option (ℕ × ℕ)
  | p, [] => some p
  | p, s :: ss => (s.next n p).bind fun q => run n q ss

/-- `ss` is a path in `Γ_n` from `p` to `q`. -/
def IsPath (n : ℕ) (p q : ℕ × ℕ) (ss : List Step) : Prop := run n p ss = some q

/-- Vertices visited by a step sequence. -/
def verts (n : ℕ) : ℕ × ℕ → List Step → List (ℕ × ℕ)
  | p, [] => [p]
  | p, s :: ss => p :: match s.next n p with
    | some q => verts n q ss
    | none => []

/-- Weight of a path: `H` at height `y` in strip `c` gives `w(y, c)`, a `D` ending at height
  `y+1` gives `w((y+1)', c)`, `V` gives `1`. -/
def pathWeight (w : ℕ → Bool → ℕ → R) : ℕ × ℕ → List Step → R
  | _, [] => 1
  | (c, y), .H :: ss => w y false c * pathWeight w (c + 1, y) ss
  | (c, y), .D :: ss => w (y + 1) true c * pathWeight w (c + 1, y + 1) ss
  | (c, y), .V :: ss => pathWeight w (c, y + 1) ss

/-- A valid one-row filling `v_0, …, v_{a-1}` with `v_0 = y` unprimed. -/
structure IsRowFill (n y a : ℕ) (v : Fin a → ℕ × Bool) : Prop where
  first : ∀ h : 0 < a, v ⟨0, h⟩ = (y, false)
  range : ∀ t, 1 ≤ (v t).1 ∧ (v t).1 ≤ n
  mono : ∀ (t : ℕ) (h : t + 1 < a),
    code (v ⟨t, by omega⟩).1 (v ⟨t, by omega⟩).2 ≤ code (v ⟨t + 1, h⟩).1 (v ⟨t + 1, h⟩).2
  primed_once : ∀ t t' : Fin a, t < t' → (v t).2 = true → (v t').2 = true → (v t).1 ≠ (v t').1

/-! ### Helpers for Lemma 9 -/

namespace OneRow

/-- The one-row filling read off a step sequence started at height `y`: one entry per
  `H` or `D` step. -/
def rowOfPath : ℕ → List Step → List (ℕ × Bool)
  | _, [] => []
  | y, .H :: ss => (y, false) :: rowOfPath y ss
  | y, .D :: ss => (y + 1, true) :: rowOfPath (y + 1) ss
  | y, .V :: ss => rowOfPath (y + 1) ss

/-- `x` may follow an entry of height `h`. -/
def StepOK (n h : ℕ) (x : ℕ × Bool) : Prop :=
  x.1 ≤ n ∧ (if x.2 then h + 1 ≤ x.1 else h ≤ x.1)

/-- Consecutive entries are admissible. -/
def RowChain (n : ℕ) (L : List (ℕ × Bool)) : Prop :=
  ∀ i (hi : i + 1 < L.length), StepOK n (L[i]'(by omega)).1 L[i + 1]

/-- The step sequence of a filling continuing from height `h`. -/
def toPath (n : ℕ) : ℕ → List (ℕ × Bool) → List Step
  | h, [] => List.replicate (n - h) .V
  | h, (k, b) :: L => if b then List.replicate (k - 1 - h) .V ++ .D :: toPath n k L
      else List.replicate (k - h) .V ++ .H :: toPath n k L

lemma stepOK_mono {n h h' : ℕ} {x : ℕ × Bool} (hx : StepOK n h' x) (hh : h ≤ h') :
    StepOK n h x := by
  obtain ⟨k, _ | _⟩ := x <;> simp [StepOK] at hx ⊢ <;> omega

lemma rowChain_cons {n : ℕ} (x : ℕ × Bool) (L : List (ℕ × Bool)) :
    RowChain n (x :: L) ↔ (∀ h0 : 0 < L.length, StepOK n x.1 L[0]) ∧ RowChain n L := by
  constructor
  · intro h
    exact ⟨fun h0 => h 0 (by simp; omega), fun i hi => h (i + 1) (by simp; omega)⟩
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => exact h0 (by simp at hi; omega)
    | succ i => exact h1 i (by simp at hi; omega)

lemma run_H (n c y : ℕ) (ss : List Step) : run n (c, y) (.H :: ss) = run n (c + 1, y) ss := by
  simp [run, Step.next]

lemma run_D {n c y : ℕ} {ss : List Step} {q : ℕ × ℕ} (h : run n (c, y) (.D :: ss) = some q) :
    (1 ≤ c ∧ 1 ≤ y ∧ y + 1 ≤ n) ∧ run n (c + 1, y + 1) ss = some q := by
  by_cases hc : 1 ≤ c ∧ 1 ≤ y ∧ y + 1 ≤ n
  · rw [run, Step.next, ite_eq_left hc] at h
    exact ⟨hc, by simpa using h⟩
  · rw [run, Step.next, ite_eq_right hc] at h
    simp at h

lemma run_V {n c y : ℕ} {ss : List Step} {q : ℕ × ℕ} (h : run n (c, y) (.V :: ss) = some q) :
    (1 ≤ c ∧ y + 1 ≤ n) ∧ run n (c, y + 1) ss = some q := by
  by_cases hc : 1 ≤ c ∧ y + 1 ≤ n
  · rw [run, Step.next, ite_eq_left hc] at h
    exact ⟨hc, by simpa using h⟩
  · rw [run, Step.next, ite_eq_right hc] at h
    simp at h

lemma run_D_of {n c y : ℕ} (ss : List Step) (hc : 1 ≤ c ∧ 1 ≤ y ∧ y + 1 ≤ n) :
    run n (c, y) (.D :: ss) = run n (c + 1, y + 1) ss := by
  rw [run, Step.next, ite_eq_left hc]; rfl

lemma run_V_of {n c y : ℕ} (ss : List Step) (hc : 1 ≤ c ∧ y + 1 ≤ n) :
    run n (c, y) (.V :: ss) = run n (c, y + 1) ss := by
  rw [run, Step.next, ite_eq_left hc]; rfl

lemma run_fst {n : ℕ} : ∀ (ss : List Step) (c y : ℕ) (q : ℕ × ℕ), run n (c, y) ss = some q →
    q.1 = c + (rowOfPath y ss).length ∧ y ≤ q.2 := by
  intro ss
  induction ss with
  | nil => intro c y q h; simp [run] at h; subst h; simp [rowOfPath]
  | cons s ss ih =>
    intro c y q h
    cases s with
    | H =>
      rw [run_H] at h
      have := ih _ _ _ h
      simp only [rowOfPath, List.length_cons]; omega
    | D =>
      have := ih _ _ _ (run_D h).2
      simp only [rowOfPath, List.length_cons]; omega
    | V =>
      have := ih _ _ _ (run_V h).2
      simp only [rowOfPath]; omega

lemma rowOfPath_head : ∀ (ss : List Step) (y : ℕ) (x : ℕ × Bool) (L : List (ℕ × Bool)),
    rowOfPath y ss = x :: L → (if x.2 then y + 1 ≤ x.1 else y ≤ x.1) := by
  intro ss
  induction ss with
  | nil => intro y x L h; simp [rowOfPath] at h
  | cons s ss ih =>
    intro y x L h
    cases s with
    | H => simp only [rowOfPath, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
    | D => simp only [rowOfPath, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
    | V =>
      have := ih _ _ _ h
      obtain ⟨k, _ | _⟩ := x <;> simp at this ⊢ <;> omega

lemma rowOfPath_inj {n : ℕ} : ∀ (s1 s2 : List Step) (c y : ℕ) (q : ℕ × ℕ),
    run n (c, y) s1 = some q → run n (c, y) s2 = some q → rowOfPath y s1 = rowOfPath y s2 →
    s1 = s2 := by
  intro s1
  induction s1 with
  | nil =>
    intro s2 c y q h1 h2 h
    simp only [run, Option.some.injEq] at h1
    subst h1
    cases s2 with
    | nil => rfl
    | cons t s2 =>
      cases t with
      | H => simp [rowOfPath] at h
      | D => simp [rowOfPath] at h
      | V => have := (run_fst _ _ _ _ (run_V h2).2).2; simp at this
  | cons t1 s1 ih =>
    intro s2 c y q h1 h2 h
    cases s2 with
    | nil =>
      simp only [run, Option.some.injEq] at h2
      subst h2
      cases t1 with
      | H => simp [rowOfPath] at h
      | D => simp [rowOfPath] at h
      | V => have := (run_fst _ _ _ _ (run_V h1).2).2; simp at this
    | cons t2 s2 =>
      cases t1 <;> cases t2
      · rw [run_H] at h1 h2
        simp only [rowOfPath, List.cons.injEq, true_and] at h
        rw [ih s2 _ _ _ h1 h2 h]
      · simp [rowOfPath] at h
      · simp only [rowOfPath] at h
        have := rowOfPath_head s2 (y + 1) _ _ h.symm
        simp at this
      · simp [rowOfPath] at h
      · simp only [rowOfPath, List.cons.injEq, true_and] at h
        rw [ih s2 _ _ _ (run_D h1).2 (run_D h2).2 h]
      · simp only [rowOfPath] at h
        have := rowOfPath_head s2 (y + 1) _ _ h.symm
        simp at this
      · simp only [rowOfPath] at h
        have := rowOfPath_head s1 (y + 1) _ _ h
        simp at this
      · simp only [rowOfPath] at h
        have := rowOfPath_head s1 (y + 1) _ _ h
        simp at this
      · simp only [rowOfPath] at h
        rw [ih s2 _ _ _ (run_V h1).2 (run_V h2).2 h]

lemma rowChain_of_run {n : ℕ} : ∀ (ss : List Step) (c y : ℕ) (q : ℕ × ℕ),
    run n (c, y) ss = some q → y ≤ n →
    (∀ h0 : 0 < (rowOfPath y ss).length, StepOK n y (rowOfPath y ss)[0]) ∧
      RowChain n (rowOfPath y ss) := by
  intro ss
  induction ss with
  | nil =>
    intro c y q _ _
    refine ⟨fun h0 => by simp [rowOfPath] at h0, fun i hi => by simp [rowOfPath] at hi⟩
  | cons s ss ih =>
    intro c y q h hy
    cases s with
    | H =>
      rw [run_H] at h
      obtain ⟨ih1, ih2⟩ := ih _ _ _ h hy
      simp only [rowOfPath]
      refine ⟨fun _ => ?_, (rowChain_cons _ _).2 ⟨ih1, ih2⟩⟩
      simp [StepOK]; omega
    | D =>
      obtain ⟨hc, h⟩ := run_D h
      obtain ⟨ih1, ih2⟩ := ih _ _ _ h hc.2.2
      simp only [rowOfPath]
      refine ⟨fun _ => ?_, (rowChain_cons _ _).2 ⟨ih1, ih2⟩⟩
      simp [StepOK]; omega
    | V =>
      obtain ⟨hc, h⟩ := run_V h
      obtain ⟨ih1, ih2⟩ := ih _ _ _ h hc.2
      simp only [rowOfPath]
      exact ⟨fun h0 => stepOK_mono (ih1 h0) (by omega), ih2⟩

lemma rowChain_mono {n : ℕ} {L : List (ℕ × Bool)} (hL : RowChain n L) :
    ∀ j (hj : j < L.length) i (_ : i ≤ j), (L[i]'(by omega)).1 ≤ (L[j]).1 := by
  intro j
  induction j with
  | zero => intro hj i hi; obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have h1 := ih (by omega) i (by omega)
      have h2 := (hL j hj).2
      split_ifs at h2 <;> omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

lemma isRowFill_of_chain {n y a : ℕ} (L : List (ℕ × Bool)) (hlen : L.length = a)
    (hy : 1 ≤ y ∧ y ≤ n) (h0 : ∀ h : 0 < L.length, L[0] = (y, false)) (hL : RowChain n L) :
    IsRowFill n y a (fun t => L[t.1]'(by rw [hlen]; exact t.2)) where
  first h := h0 (by omega)
  range t := by
    obtain ⟨t, ht⟩ := t
    dsimp only
    have ha : 0 < L.length := by omega
    have h0' := h0 ha
    have hm := rowChain_mono hL t (by omega) 0 (Nat.zero_le _)
    simp only [h0'] at hm
    refine ⟨by omega, ?_⟩
    cases t with
    | zero => simp only [h0']; omega
    | succ s => exact (hL s (by omega)).1
  mono t ht := by
    dsimp only
    have h2 := (hL t (by omega)).2
    simp only [code]
    split_ifs at h2 ⊢ <;> omega
  primed_once t t' htt' _ ht' := by
    obtain ⟨t, htl⟩ := t
    obtain ⟨t', htl'⟩ := t'
    simp only [Fin.mk_lt_mk] at htt'
    dsimp only at ht' ⊢
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    have h2 := (hL s (by omega)).2
    rw [ite_eq_left ht'] at h2
    have hm := rowChain_mono hL s (by omega) t (by omega)
    omega

lemma stepOK_of_code {n k k' : ℕ} {b b' : Bool} (hk : 1 ≤ k) (hk' : k' ≤ n)
    (hm : code k b ≤ code k' b') (hp : b = true → b' = true → k ≠ k') : StepOK n k (k', b') := by
  cases b <;> cases b' <;> simp [code, StepOK] at hm hp ⊢ <;> omega

lemma rowChain_ofFn {n y a : ℕ} {v : Fin a → ℕ × Bool} (hv : IsRowFill n y a v) :
    RowChain n (List.ofFn v) := by
  intro i hi
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  exact stepOK_of_code (hv.range _).1 (hv.range _).2 (hv.mono i hi)
    (hv.primed_once ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def]))

lemma run_replicate_V {n c : ℕ} (hc : 1 ≤ c) (s : List Step) :
    ∀ j h, h + j ≤ n → run n (c, h) (List.replicate j .V ++ s) = run n (c, h + j) s := by
  intro j
  induction j with
  | zero => intro h _; simp
  | succ j ih =>
    intro h hj
    rw [List.replicate_succ, List.cons_append, run_V_of _ ⟨hc, by omega⟩, ih (h + 1) (by omega),
      show h + 1 + j = h + (j + 1) by omega]

lemma rowOfPath_replicate_V (s : List Step) :
    ∀ j h, rowOfPath h (List.replicate j .V ++ s) = rowOfPath (h + j) s := by
  intro j
  induction j with
  | zero => intro h; simp
  | succ j ih =>
    intro h
    rw [List.replicate_succ, List.cons_append, rowOfPath, ih (h + 1),
      show h + 1 + j = h + (j + 1) by omega]

lemma toPath_spec (n : ℕ) : ∀ (L : List (ℕ × Bool)) (c h : ℕ), 1 ≤ c → 1 ≤ h → h ≤ n →
    (∀ h0 : 0 < L.length, StepOK n h L[0]) → RowChain n L →
    run n (c, h) (toPath n h L) = some (c + L.length, n) ∧ rowOfPath h (toPath n h L) = L := by
  intro L
  induction L with
  | nil =>
    intro c h hc hh hn _ _
    rw [toPath, ← List.append_nil (List.replicate _ _), run_replicate_V hc _ _ _ (by omega),
      rowOfPath_replicate_V]
    simp [run, rowOfPath, show h + (n - h) = n by omega]
  | cons x L ih =>
    intro c h hc hh hn hd hL
    obtain ⟨k, b⟩ := x
    have hd' := hd (by simp)
    simp only [List.getElem_cons_zero] at hd'
    obtain ⟨hk, hb⟩ := hd'
    obtain ⟨hL1, hL2⟩ := (rowChain_cons _ _).1 hL
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨ih1, ih2⟩ := ih (c + 1) k (by omega) (by omega) hk hL1 hL2
      simp only [toPath, Bool.false_eq_true, ↓reduceIte]
      rw [run_replicate_V hc _ _ _ (by omega), rowOfPath_replicate_V,
        show h + (k - h) = k by omega, run_H, ih1, rowOfPath, ih2]
      simp; omega
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨ih1, ih2⟩ := ih (c + 1) k (by omega) (by omega) hk hL1 hL2
      simp only [toPath, ↓reduceIte]
      rw [run_replicate_V hc _ _ _ (by omega), rowOfPath_replicate_V,
        show h + (k - 1 - h) = k - 1 by omega, run_D_of _ ⟨hc, by omega, by omega⟩,
        show k - 1 + 1 = k by omega, ih1, rowOfPath, show k - 1 + 1 = k by omega, ih2]
      simp; omega

lemma pathWeight_eq (w : ℕ → Bool → ℕ → R) : ∀ (ss : List Step) (c y a : ℕ)
    (hlen : (rowOfPath y ss).length = a),
    pathWeight w (c, y) ss = ∏ t : Fin a, w ((rowOfPath y ss)[t.1]'(by rw [hlen]; exact t.2)).1
      ((rowOfPath y ss)[t.1]'(by rw [hlen]; exact t.2)).2 (c + t) := by
  intro ss
  induction ss with
  | nil => intro c y a hlen; simp [rowOfPath] at hlen; subst hlen; simp [pathWeight]
  | cons s ss ih =>
    intro c y a hlen
    cases s with
    | H =>
      cases a with
      | zero => simp [rowOfPath] at hlen
      | succ a =>
        rw [pathWeight, Fin.prod_univ_succ, ih (c + 1) y a (by simpa [rowOfPath] using hlen)]
        simp only [rowOfPath, Fin.val_zero, List.getElem_cons_zero, add_zero, Fin.val_succ,
          List.getElem_cons_succ]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [show c + 1 + (t : ℕ) = c + ((t : ℕ) + 1) by omega]
    | D =>
      cases a with
      | zero => simp [rowOfPath] at hlen
      | succ a =>
        rw [pathWeight, Fin.prod_univ_succ, ih (c + 1) (y + 1) a (by simpa [rowOfPath] using hlen)]
        simp only [rowOfPath, Fin.val_zero, List.getElem_cons_zero, add_zero, Fin.val_succ,
          List.getElem_cons_succ]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [show c + 1 + (t : ℕ) = c + ((t : ℕ) + 1) by omega]
    | V =>
      rw [pathWeight, ih c (y + 1) a (by simpa [rowOfPath] using hlen)]
      rfl

lemma rowOfPath_length {n y a : ℕ} {ss : List Step} (hp : IsPath n (0, y) (a, n) ss) :
    (rowOfPath y ss).length = a := by
  have := (run_fst ss 0 y _ hp).1
  simp at this; omega

lemma isRowFill_rowOfPath {n y a : ℕ} (hy : 1 ≤ y ∧ y ≤ n) {ss : List Step}
    (hp : IsPath n (0, y) (a, n) ss) :
    IsRowFill n y a (fun t => (rowOfPath y ss)[t.1]'(by rw [rowOfPath_length hp]; exact t.2)) := by
  refine isRowFill_of_chain _ (rowOfPath_length hp) hy ?_ (rowChain_of_run ss 0 y _ hp hy.2).2
  intro h0
  cases ss with
  | nil => simp [rowOfPath] at h0
  | cons s ss =>
    cases s with
    | H => simp [rowOfPath]
    | D => have := (run_D hp).1; omega
    | V => have := (run_V hp).1; omega

end OneRow

/-! ### Helpers for Lemma 10 -/

namespace NonCross

/-- Consecutive vertices differ by an `H`, `D` or `V` step. -/
def GoodVerts : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | v :: w :: rest =>
    (w = (v.1 + 1, v.2) ∨ w = (v.1 + 1, v.2 + 1) ∨ w = (v.1, v.2 + 1)) ∧ GoodVerts (w :: rest)

lemma verts_cons (n : ℕ) (p : ℕ × ℕ) (P : List Step) : ∃ tl, verts n p P = p :: tl := by
  cases P <;> exact ⟨_, rfl⟩

lemma goodVerts_verts (n : ℕ) : ∀ (P : List Step) (p : ℕ × ℕ), GoodVerts (verts n p P) := by
  intro P
  induction P with
  | nil => intro p; simp [verts, GoodVerts]
  | cons s ss ih =>
    intro p
    simp only [verts]
    rcases hq : s.next n p with _ | q
    · simp [GoodVerts]
    · obtain ⟨tl, htl⟩ := verts_cons n q ss
      have := ih q
      simp only [htl] at this ⊢
      refine ⟨?_, this⟩
      obtain ⟨c, y⟩ := p
      cases s with
      | H => simp only [Step.next, Option.some.injEq] at hq; subst hq; simp
      | D => simp only [Step.next] at hq; split_ifs at hq; cases hq; simp
      | V => simp only [Step.next] at hq; split_ifs at hq; cases hq; simp

lemma goodVerts_tail {v : ℕ × ℕ} {rest : List (ℕ × ℕ)} (h : GoodVerts (v :: rest)) :
    GoodVerts rest := by
  cases rest with
  | nil => trivial
  | cons w rest => exact h.2

lemma goodVerts_le : ∀ (rest : List (ℕ × ℕ)) (v : ℕ × ℕ), GoodVerts (v :: rest) →
    ∀ u ∈ v :: rest, v.1 ≤ u.1 ∧ v.2 ≤ u.2 := by
  intro rest
  induction rest with
  | nil => intro v _ u hu; simp at hu; subst hu; simp
  | cons w rest ih =>
    intro v h u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp
    · have := ih w h.2 u hu
      obtain ⟨v1, v2⟩ := v
      obtain ⟨w1, w2⟩ := w
      rcases h.1 with h1 | h1 | h1 <;> simp only [Prod.mk.injEq] at h1 <;> simp at this ⊢ <;> omega

lemma goodVerts_contig : ∀ (L : List (ℕ × ℕ)), GoodVerts L → ∀ x a c h, (x, a) ∈ L →
    (x, c) ∈ L → a ≤ h → h ≤ c → (x, h) ∈ L := by
  intro L
  induction L with
  | nil => intro _ x a c h ha; simp at ha
  | cons v rest ih =>
    intro hg x a c h ha hc hah hhc
    have hle := goodVerts_le rest v hg
    rcases List.mem_cons.1 hc with hcv | hcr
    · have := (hle _ ha).2
      rw [← hcv] at this
      simp at this
      obtain rfl : h = c := by omega
      rw [hcv]; exact List.mem_cons_self
    rcases List.mem_cons.1 ha with hav | har
    · rcases Nat.eq_or_lt_of_le hah with rfl | hlt
      · rw [hav]; exact List.mem_cons_self
      cases rest with
      | nil => simp at hcr
      | cons w rest' =>
        have hw := (goodVerts_le rest' w hg.2 _ hcr).1
        rw [← hav] at hg
        rcases hg.1 with h1 | h1 | h1
        · rw [h1] at hw; simp at hw
        · rw [h1] at hw; simp at hw
        · exact List.mem_cons_of_mem _
            (ih hg.2 x (a + 1) c h (by rw [h1]; exact List.mem_cons_self) hcr hlt hhc)
    · exact List.mem_cons_of_mem _ (ih (goodVerts_tail hg) x a c h har hcr hah hhc)

lemma goodVerts_trans : ∀ (L : List (ℕ × ℕ)), GoodVerts L → ∀ x a c, (x, a) ∈ L →
    (x + 1, c) ∈ L → ∃ e e', (x, e) ∈ L ∧ (x + 1, e') ∈ L ∧ a ≤ e ∧ e ≤ e' ∧ e' ≤ e + 1 ∧
      e' ≤ c := by
  intro L
  induction L with
  | nil => intro _ x a c ha; simp at ha
  | cons v rest ih =>
    intro hg x a c ha hc
    have hle := goodVerts_le rest v hg
    rcases List.mem_cons.1 hc with hcv | hcr
    · have := (hle _ ha).1
      rw [← hcv] at this
      simp at this
    rcases List.mem_cons.1 ha with hav | har
    · cases rest with
      | nil => simp at hcr
      | cons w rest' =>
        have hw := goodVerts_le rest' w hg.2 _ hcr
        rw [← hav] at hg
        rcases hg.1 with h1 | h1 | h1
        · rw [h1] at hw
          refine ⟨a, a, by rw [hav]; exact List.mem_cons_self, ?_, le_rfl, le_rfl, by omega,
            by simpa using hw.2⟩
          rw [← h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [h1] at hw
          refine ⟨a, a + 1, by rw [hav]; exact List.mem_cons_self, ?_, le_rfl, by omega, le_rfl,
            by simpa using hw.2⟩
          rw [← h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨e, e', he, he', h3⟩ := ih hg.2 x (a + 1) c
            (by rw [h1]; exact List.mem_cons_self) hcr
          exact ⟨e, e', List.mem_cons_of_mem _ he, List.mem_cons_of_mem _ he', by omega⟩
    · obtain ⟨e, e', he, he', h3⟩ := ih (goodVerts_tail hg) x a c har hcr
      exact ⟨e, e', List.mem_cons_of_mem _ he, List.mem_cons_of_mem _ he', h3⟩

lemma order_line {Lp Lq : List (ℕ × ℕ)} (hp : GoodVerts Lp) (hq : GoodVerts Lq)
    (hd : List.Disjoint Lp Lq) {x a b c d : ℕ} (ha : (x, a) ∈ Lp) (hb : (x, b) ∈ Lq)
    (hc : (x, c) ∈ Lp) (hdd : (x, d) ∈ Lq) (hab : a < b) : c < d := by
  by_contra hcd
  push Not at hcd
  rcases Nat.lt_or_ge d a with h | h
  · exact hd ha (goodVerts_contig Lq hq x d b a hdd hb h.le hab.le)
  · exact hd (goodVerts_contig Lp hp x a c d ha hc h hcd) hdd

lemma order_step {Lp Lq : List (ℕ × ℕ)} (hp : GoodVerts Lp) (hq : GoodVerts Lq)
    (hd : List.Disjoint Lp Lq) {x a b c d : ℕ} (ha : (x, a) ∈ Lp) (hb : (x, b) ∈ Lq)
    (hc : (x + 1, c) ∈ Lp) (hdd : (x + 1, d) ∈ Lq) (hab : a < b) : c < d := by
  obtain ⟨e, e', he, he', hae, hee', he'1, he'c⟩ := goodVerts_trans Lp hp x a c ha hc
  obtain ⟨f, f', hf, hf', hbf, hff', hf'1, hf'd⟩ := goodVerts_trans Lq hq x b d hb hdd
  have heb : e < b := by
    by_contra h
    push Not at h
    exact hd (goodVerts_contig Lp hp x a e b ha he hab.le h) hb
  by_contra hcd
  push Not at hcd
  exact hd (goodVerts_contig Lp hp (x + 1) e' c f' he' hc (by omega) (by omega)) hf'

lemma order_all {L1 L2 : List (ℕ × ℕ)} (g1 : GoodVerts L1) (g2 : GoodVerts L2)
    (hd : List.Disjoint L1 L2) (x₀ x₁ : ℕ)
    (h1 : ∀ x, x₀ ≤ x → x ≤ x₁ → ∃ v ∈ L1, v.1 = x)
    (h2 : ∀ x, x₀ ≤ x → x ≤ x₁ → ∃ v ∈ L2, v.1 = x) {a b : ℕ}
    (ha : (x₀, a) ∈ L1) (hb : (x₀, b) ∈ L2) (hab : a < b) :
    ∀ x, x₀ ≤ x → x ≤ x₁ → ∀ v ∈ L1, ∀ v' ∈ L2, v.1 = x → v'.1 = x → v.2 < v'.2 := by
  have wit : ∀ k, x₀ + k ≤ x₁ → ∃ a b, (x₀ + k, a) ∈ L1 ∧ (x₀ + k, b) ∈ L2 ∧ a < b := by
    intro k
    induction k with
    | zero => intro _; exact ⟨a, b, ha, hb, hab⟩
    | succ k ih =>
      intro hk
      obtain ⟨a', b', ha', hb', hab'⟩ := ih (by omega)
      obtain ⟨v, hv, hvx⟩ := h1 (x₀ + k + 1) (by omega) (by omega)
      obtain ⟨v', hv', hvx'⟩ := h2 (x₀ + k + 1) (by omega) (by omega)
      have hv2 : (x₀ + k + 1, v.2) ∈ L1 := by rw [← hvx]; exact hv
      have hv2' : (x₀ + k + 1, v'.2) ∈ L2 := by rw [← hvx']; exact hv'
      exact ⟨v.2, v'.2, hv2, hv2', order_step g1 g2 hd ha' hb' hv2 hv2' hab'⟩
  intro x hx0 hx1 v hv v' hv' hvx hvx'
  obtain ⟨a', b', ha', hb', hab'⟩ := wit (x - x₀) (by omega)
  rw [show x₀ + (x - x₀) = x by omega] at ha' hb'
  have hv2 : (x, v.2) ∈ L1 := by rw [← hvx]; exact hv
  have hv2' : (x, v'.2) ∈ L2 := by rw [← hvx']; exact hv'
  exact order_line g1 g2 hd ha' hb' hv2 hv2' hab'

end NonCross

open OneRow in
/-- **Lemma 9 (lem:onerow).** Paths `s_y → e_a` ↔ one-row fillings, weight-preserving. -/
theorem lem_onerow (n y a : ℕ) (hy : 1 ≤ y ∧ y ≤ n) (ha : 1 ≤ a) (w : ℕ → Bool → ℕ → R) :
    ∃ e : {ss // IsPath n (0, y) (a, n) ss} ≃ {v : Fin a → ℕ × Bool // IsRowFill n y a v},
      ∀ p, pathWeight w (0, y) p.1 = ∏ t, w ((e p).1 t).1 ((e p).1 t).2 t := by
  let f : {ss // IsPath n (0, y) (a, n) ss} → {v : Fin a → ℕ × Bool // IsRowFill n y a v} :=
    fun p => ⟨fun t => (rowOfPath y p.1)[t.1]'(by rw [rowOfPath_length p.2]; exact t.2),
      isRowFill_rowOfPath hy p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨s1, h1⟩ ⟨s2, h2⟩ h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      apply rowOfPath_inj s1 s2 0 y _ h1 h2
      apply List.ext_getElem (by rw [rowOfPath_length h1, rowOfPath_length h2])
      intro i hi1 hi2
      have := congrFun h' ⟨i, by rw [rowOfPath_length h1] at hi1; exact hi1⟩
      simpa [f] using this
    · rintro ⟨v, hv⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h0 : v 0 = (y, false) := by simpa using hv.first (by omega)
      have hL : List.ofFn v = (y, false) :: List.ofFn (fun i : Fin a' => v i.succ) := by
        rw [List.ofFn_succ, h0]
      have hc := rowChain_ofFn hv
      rw [hL, rowChain_cons] at hc
      obtain ⟨hrun, hrow⟩ := toPath_spec n _ 1 y le_rfl hy.1 hy.2 hc.1 hc.2
      have hrow' : rowOfPath y (.H :: toPath n y (List.ofFn (fun i : Fin a' => v i.succ))) =
          List.ofFn v := by
        rw [hL, rowOfPath, hrow]
      refine ⟨⟨.H :: toPath n y (List.ofFn (fun i : Fin a' => v i.succ)), ?_⟩, ?_⟩
      · show run n (0, y) _ = some (a' + 1, n)
        rw [run_H, hrun]; simp; omega
      · apply Subtype.ext
        funext t
        simp only [f]
        rw [List.getElem_of_eq hrow']
        simp only [List.getElem_ofFn]
  refine ⟨Equiv.ofBijective f hf, fun p => ?_⟩
  rw [pathWeight_eq w p.1 0 y a (rowOfPath_length p.2)]
  simp [f]

open NonCross in
/-- **Lemma 10 (lem:noncross).** Vertex-disjoint paths meeting the lines `x = x₀, …, x₁` keep
  their vertical order on all of them. -/
theorem lem_noncross (n : ℕ) (p r : ℕ × ℕ) (P Q : List Step)
    (hdisj : List.Disjoint (verts n p P) (verts n r Q)) (x₀ x₁ : ℕ)
    (hP : ∀ x, x₀ ≤ x → x ≤ x₁ → ∃ v ∈ verts n p P, v.1 = x)
    (hQ : ∀ x, x₀ ≤ x → x ≤ x₁ → ∃ v ∈ verts n r Q, v.1 = x) :
    (∀ x, x₀ ≤ x → x ≤ x₁ → ∀ v ∈ verts n p P, ∀ v' ∈ verts n r Q, v.1 = x → v'.1 = x →
        v.2 < v'.2) ∨
      (∀ x, x₀ ≤ x → x ≤ x₁ → ∀ v ∈ verts n p P, ∀ v' ∈ verts n r Q, v.1 = x → v'.1 = x →
        v'.2 < v.2) := by
  have gP := goodVerts_verts n P p
  have gQ := goodVerts_verts n Q r
  by_cases hx : x₀ ≤ x₁
  swap
  · left; intro x h1 h2; omega
  obtain ⟨v, hv, hvx⟩ := hP x₀ le_rfl hx
  obtain ⟨u, hu, hux⟩ := hQ x₀ le_rfl hx
  have hv2 : (x₀, v.2) ∈ verts n p P := by rw [← hvx]; exact hv
  have hu2 : (x₀, u.2) ∈ verts n r Q := by rw [← hux]; exact hu
  rcases lt_trichotomy v.2 u.2 with h | h | h
  · exact Or.inl (order_all gP gQ hdisj x₀ x₁ hP hQ hv2 hu2 h)
  · exact (hdisj hv2 (by rw [h]; exact hu2)).elim
  · right
    intro x h1 h2 w hw w' hw' e1 e2
    exact order_all gQ gP hdisj.symm x₀ x₁ hQ hP hu2 hv2 h x h1 h2 w' hw' w hw e2 e1

/-! ### The path side of the Pfaffian theorem: splitting, tail swap, cancellation -/

namespace PathPf

/-- Potential `c + y`; strictly increases along every step. -/
def pot_pf (v : ℕ × ℕ) : ℕ := v.1 + v.2

lemma next_pot_pf {n : ℕ} {s : Step} {p q : ℕ × ℕ} (h : s.next n p = some q) :
    pot_pf p < pot_pf q ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  obtain ⟨c, y⟩ := p
  cases s with
  | H => simp only [Step.next, Option.some.injEq] at h; subst h; simp [pot_pf]
  | D => simp only [Step.next] at h; split_ifs at h; cases h; simp [pot_pf]; omega
  | V => simp only [Step.next] at h; split_ifs at h; cases h; simp [pot_pf]

lemma run_append_pf (n : ℕ) : ∀ (s1 s2 : List Step) (p : ℕ × ℕ),
    run n p (s1 ++ s2) = (run n p s1).bind fun q => run n q s2
  | [], s2, p => by simp [run]
  | s :: s1, s2, p => by
      simp only [List.cons_append, run]
      rcases s.next n p with _ | q
      · rfl
      · simp only [Option.bind_some]; exact run_append_pf n s1 s2 q

lemma run_append_of_pf {n : ℕ} {s1 : List Step} {p q : ℕ × ℕ} (h : run n p s1 = some q)
    (s2 : List Step) : run n p (s1 ++ s2) = run n q s2 := by
  rw [run_append_pf, h]; rfl

lemma verts_ne_nil_pf (n : ℕ) (p : ℕ × ℕ) (ss : List Step) : verts n p ss ≠ [] := by
  cases ss <;> simp [verts]

lemma verts_head_pf (n : ℕ) (p : ℕ × ℕ) (ss : List Step) : (verts n p ss).head? = some p := by
  cases ss <;> simp [verts]

lemma verts_append_pf {n : ℕ} : ∀ {s1 : List Step} {p q : ℕ × ℕ}, run n p s1 = some q →
    ∀ s2 : List Step, verts n p (s1 ++ s2) = (verts n p s1).dropLast ++ verts n q s2
  | [], p, q, h, s2 => by simp only [run, Option.some.injEq] at h; subst h; simp [verts]
  | s :: s1, p, q, h, s2 => by
      simp only [run] at h
      rcases hs : s.next n p with _ | p'
      · rw [hs] at h; simp at h
      · rw [hs, Option.bind_some] at h
        simp only [List.cons_append, verts, hs]
        rw [verts_append_pf h s2, List.dropLast_cons_of_ne_nil (verts_ne_nil_pf n p' s1)]
        simp

lemma verts_getLast_pf {n : ℕ} : ∀ {ss : List Step} {p q : ℕ × ℕ}, run n p ss = some q →
    (verts n p ss).getLast (verts_ne_nil_pf n p ss) = q
  | [], p, q, h => by simp only [run, Option.some.injEq] at h; subst h; simp [verts]
  | s :: ss, p, q, h => by
      simp only [run] at h
      rcases hs : s.next n p with _ | p'
      · rw [hs] at h; simp at h
      · rw [hs, Option.bind_some] at h
        simp only [verts, hs]
        rw [List.getLast_cons (verts_ne_nil_pf n p' ss)]
        exact verts_getLast_pf h

lemma verts_length_pf {n : ℕ} : ∀ {ss : List Step} {p q : ℕ × ℕ}, run n p ss = some q →
    (verts n p ss).length = ss.length + 1
  | [], p, q, _ => by simp [verts]
  | s :: ss, p, q, h => by
      simp only [run] at h
      rcases hs : s.next n p with _ | p'
      · rw [hs] at h; simp at h
      · rw [hs, Option.bind_some] at h
        simp only [verts, hs, List.length_cons]
        rw [verts_length_pf h]

/-- Vertices are strictly increasing in potential (also for invalid step lists). -/
lemma verts_chain_pf (n : ℕ) : ∀ (ss : List Step) (p : ℕ × ℕ),
    (verts n p ss).Pairwise (fun u v => pot_pf u < pot_pf v) ∧ ∀ v ∈ verts n p ss, pot_pf p ≤ pot_pf v
  | [], p => by simp [verts]
  | s :: ss, p => by
      simp only [verts]
      rcases hs : s.next n p with _ | p'
      · simp
      · simp only
        obtain ⟨ih1, ih2⟩ := verts_chain_pf n ss p'
        have hp := (next_pot_pf hs).1
        refine ⟨List.pairwise_cons.2 ⟨fun v hv => lt_of_lt_of_le hp (ih2 v hv), ih1⟩, ?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact le_rfl
        · exact le_of_lt (lt_of_lt_of_le hp (ih2 v hv))

lemma verts_nodup_pf (n : ℕ) (ss : List Step) (p : ℕ × ℕ) : (verts n p ss).Nodup :=
  (verts_chain_pf n ss p).1.imp fun h e => by rw [e] at h; exact lt_irrefl _ h

lemma run_take_getElem_pf {n : ℕ} : ∀ {ss : List Step} {p q : ℕ × ℕ}, run n p ss = some q →
    ∀ (k : ℕ) (hk : k < (verts n p ss).length), run n p (ss.take k) = some ((verts n p ss)[k])
  | [], p, q, _, k, hk => by simp [verts] at hk; subst hk; simp [verts, run]
  | s :: ss, p, q, h, k, hk => by
      simp only [run] at h
      rcases hs : s.next n p with _ | p'
      · rw [hs] at h; simp at h
      · rw [hs, Option.bind_some] at h
        cases k with
        | zero => simp [verts, run]
        | succ k =>
          simp only [verts, hs, List.length_cons] at hk ⊢
          simp only [List.take_succ_cons, run, hs, Option.bind_some, List.getElem_cons_succ]
          exact run_take_getElem_pf h k (by omega)

/-- Split a valid path at one of its vertices. -/
lemma split_at_pf {n : ℕ} {ss : List Step} {p q v : ℕ × ℕ} (h : run n p ss = some q)
    (hv : v ∈ verts n p ss) :
    let k := (verts n p ss).idxOf v
    k ≤ ss.length ∧ run n p (ss.take k) = some v ∧ run n v (ss.drop k) = some q ∧
      verts n p ss = (verts n p (ss.take k)).dropLast ++ verts n v (ss.drop k) := by
  intro k
  have hk : k < (verts n p ss).length := List.idxOf_lt_length_of_mem hv
  have hkv : (verts n p ss)[k] = v := List.getElem_idxOf hk
  have h1 := run_take_getElem_pf h k hk
  rw [hkv] at h1
  have hlen := verts_length_pf h
  refine ⟨by omega, h1, ?_, ?_⟩
  · have := run_append_of_pf h1 (ss.drop k)
    rw [List.take_append_drop, h] at this
    exact this.symm
  · conv_lhs => rw [← List.take_append_drop k ss]
    exact verts_append_pf h1 _

lemma pathWeight_append_pf {R : Type*} [CommRing R] (w : ℕ → Bool → ℕ → R) {n : ℕ} :
    ∀ {s1 : List Step} {p q : ℕ × ℕ}, run n p s1 = some q → ∀ s2 : List Step,
      pathWeight w p (s1 ++ s2) = pathWeight w p s1 * pathWeight w q s2
  | [], p, q, h, s2 => by simp only [run, Option.some.injEq] at h; subst h; simp [pathWeight]
  | s :: s1, (c, y), q, h, s2 => by
      cases s with
      | H =>
        rw [OneRow.run_H] at h
        simp only [List.cons_append, pathWeight]
        rw [pathWeight_append_pf w h s2]; ring
      | D =>
        have h' := (OneRow.run_D h).2
        simp only [List.cons_append, pathWeight]
        rw [pathWeight_append_pf w h' s2]; ring
      | V =>
        have h' := (OneRow.run_V h).2
        simp only [List.cons_append, pathWeight]
        rw [pathWeight_append_pf w h' s2]

lemma run_pot_length_pf {n : ℕ} : ∀ {ss : List Step} {p q : ℕ × ℕ}, run n p ss = some q →
    pot_pf p + ss.length ≤ pot_pf q ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2
  | [], p, q, h => by simp only [run, Option.some.injEq] at h; subst h; simp
  | s :: ss, p, q, h => by
      simp only [run] at h
      rcases hs : s.next n p with _ | p'
      · rw [hs] at h; simp at h
      · rw [hs, Option.bind_some] at h
        have := run_pot_length_pf h
        have := next_pot_pf hs
        simp only [List.length_cons]; omega


/-! ### Vertices of a path line by line -/

/-- Lowest height of a path on its `t`-th line (path started at height `h`, row `L`). -/
def lo_pf (h : ℕ) (L : List (ℕ × Bool)) : ℕ → ℕ
  | 0 => h
  | t + 1 => (L.getD t (0, false)).1

/-- Highest height of a path on its `t`-th line (ending at height `q2`). -/
def hi_pf (q2 : ℕ) (L : List (ℕ × Bool)) (t : ℕ) : ℕ :=
  if t < L.length then
    (L.getD t (0, false)).1 - (if (L.getD t (0, false)).2 then 1 else 0)
  else q2

lemma lo_cons_pf (h : ℕ) (e : ℕ × Bool) (L : List (ℕ × Bool)) (t : ℕ) :
    lo_pf h (e :: L) (t + 1) = lo_pf e.1 L t := by
  cases t <;> simp [lo_pf]

lemma hi_cons_succ_pf (q2 : ℕ) (e : ℕ × Bool) (L : List (ℕ × Bool)) (t : ℕ) :
    hi_pf q2 (e :: L) (t + 1) = hi_pf q2 L t := by
  simp [hi_pf]

lemma hi_cons_zero_pf (q2 : ℕ) (e : ℕ × Bool) (L : List (ℕ × Bool)) :
    hi_pf q2 (e :: L) 0 = e.1 - (if e.2 then 1 else 0) := by
  simp [hi_pf]

lemma mem_verts_iff_pf {n : ℕ} : ∀ (ss : List Step) (c h : ℕ) (q : ℕ × ℕ), run n (c, h) ss = some q →
    ∀ x h', (x, h') ∈ verts n (c, h) ss ↔
      c ≤ x ∧ x - c ≤ (OneRow.rowOfPath h ss).length ∧
        lo_pf h (OneRow.rowOfPath h ss) (x - c) ≤ h' ∧ h' ≤ hi_pf q.2 (OneRow.rowOfPath h ss) (x - c)
  | [], c, h, q, hr, x, h' => by
      simp only [run, Option.some.injEq] at hr; subst hr
      simp only [verts, List.mem_singleton, Prod.mk.injEq, OneRow.rowOfPath, List.length_nil,
        nonpos_iff_eq_zero]
      constructor
      · rintro ⟨rfl, rfl⟩; simp [lo_pf, hi_pf]
      · rintro ⟨h1, h2, h3, h4⟩
        obtain rfl : x = c := by omega
        simp [lo_pf, hi_pf] at h3 h4; omega
  | s :: ss, c, h, q, hr, x, h' => by
      cases s with
      | H =>
        rw [OneRow.run_H] at hr
        have ih := mem_verts_iff_pf ss (c + 1) h q hr x h'
        have hd : Step.next n Step.H (c, h) = some (c + 1, h) := rfl
        simp only [verts, hd, List.mem_cons, Prod.mk.injEq, OneRow.rowOfPath, List.length_cons]
        rw [ih]
        rcases Nat.lt_or_ge c x with hx | hx
        · obtain ⟨t, rfl⟩ : ∃ t, x = c + 1 + t := ⟨x - c - 1, by omega⟩
          rw [show c + 1 + t - c = t + 1 by omega, show c + 1 + t - (c + 1) = t by omega,
            lo_cons_pf, hi_cons_succ_pf]
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h2, h3, h4⟩)
            · omega
            · exact ⟨by omega, by omega, h3, h4⟩
          · rintro ⟨-, h2, h3, h4⟩; exact Or.inr ⟨by omega, by omega, h3, h4⟩
        · constructor
          · rintro (⟨rfl, rfl⟩ | ⟨h1, -⟩)
            · simp [lo_pf, hi_pf]
            · omega
          · rintro ⟨h1, -, h3, h4⟩
            obtain rfl : x = c := by omega
            simp [lo_pf, hi_pf] at h3 h4
            left; exact ⟨rfl, by omega⟩
      | D =>
        obtain ⟨hc, hr'⟩ := OneRow.run_D hr
        have ih := mem_verts_iff_pf ss (c + 1) (h + 1) q hr' x h'
        have hd : Step.next n Step.D (c, h) = some (c + 1, h + 1) := by
          simp [Step.next, hc]
        simp only [verts, hd, List.mem_cons, Prod.mk.injEq, OneRow.rowOfPath, List.length_cons]
        rw [ih]
        rcases Nat.lt_or_ge c x with hx | hx
        · obtain ⟨t, rfl⟩ : ∃ t, x = c + 1 + t := ⟨x - c - 1, by omega⟩
          rw [show c + 1 + t - c = t + 1 by omega, show c + 1 + t - (c + 1) = t by omega,
            lo_cons_pf, hi_cons_succ_pf]
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h2, h3, h4⟩)
            · omega
            · exact ⟨by omega, by omega, h3, h4⟩
          · rintro ⟨-, h2, h3, h4⟩; exact Or.inr ⟨by omega, by omega, h3, h4⟩
        · constructor
          · rintro (⟨rfl, rfl⟩ | ⟨h1, -⟩)
            · simp [lo_pf, hi_pf]
            · omega
          · rintro ⟨h1, -, h3, h4⟩
            obtain rfl : x = c := by omega
            simp [lo_pf, hi_pf] at h3 h4
            left; exact ⟨rfl, by omega⟩
      | V =>
        obtain ⟨hc, hr'⟩ := OneRow.run_V hr
        have ih := mem_verts_iff_pf ss c (h + 1) q hr' x h'
        have hd : Step.next n Step.V (c, h) = some (c, h + 1) := by
          simp [Step.next, hc]
        -- the head `(c, h+1)` of the tail lies on line `c`
        have hhead := (mem_verts_iff_pf ss c (h + 1) q hr' c (h + 1)).1 (by
          obtain ⟨tl, htl⟩ := NonCross.verts_cons n (c, h + 1) ss
          rw [htl]; exact List.mem_cons_self)
        simp only [verts, hd, List.mem_cons, Prod.mk.injEq, OneRow.rowOfPath]
        rw [ih]
        rcases Nat.lt_or_ge c x with hx | hx
        · obtain ⟨t, rfl⟩ : ∃ t, x = c + 1 + t := ⟨x - c - 1, by omega⟩
          rw [show c + 1 + t - c = t + 1 by omega]
          simp only [lo_pf]
          constructor
          · rintro (⟨h1, -⟩ | h2)
            · omega
            · exact h2
          · intro h2; exact Or.inr h2
        · rcases Nat.lt_or_ge x c with hlt | hge
          · constructor
            · rintro (⟨rfl, -⟩ | ⟨h1, -⟩) <;> omega
            · rintro ⟨h1, -⟩; omega
          · obtain rfl : x = c := le_antisymm hx hge
            rw [Nat.sub_self] at hhead ⊢
            simp only [lo_pf] at hhead ⊢
            constructor
            · rintro (⟨-, rfl⟩ | ⟨-, h2, h3, h4⟩)
              · exact ⟨le_rfl, Nat.zero_le _, le_rfl, by omega⟩
              · exact ⟨le_rfl, h2, by omega, h4⟩
            · rintro ⟨-, h2, h3, h4⟩
              rcases Nat.eq_or_lt_of_le h3 with h3e | h3'
              · left; exact ⟨trivial, h3e.symm⟩
              · right; exact ⟨le_rfl, h2, h3', h4⟩

/-- A valid path meets every vertical line between its endpoints. -/
lemma exists_vert_on_line_pf {n : ℕ} : ∀ (ss : List Step) (p q : ℕ × ℕ), run n p ss = some q →
    ∀ x, p.1 ≤ x → x ≤ q.1 → ∃ v ∈ verts n p ss, v.1 = x
  | [], p, q, hr, x, h1, h2 => by
      simp only [run, Option.some.injEq] at hr; subst hr
      exact ⟨p, by simp [verts], by omega⟩
  | s :: ss, p, q, hr, x, h1, h2 => by
      simp only [run] at hr
      rcases hs : s.next n p with _ | p'
      · rw [hs] at hr; simp at hr
      · rw [hs, Option.bind_some] at hr
        simp only [verts, hs]
        have hp := next_pot_pf hs
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact ⟨p, List.mem_cons_self, rfl⟩
        · have hq := run_pot_length_pf hr
          by_cases hx : p'.1 ≤ x
          · obtain ⟨v, hv, hvx⟩ := exists_vert_on_line_pf ss p' q hr x hx h2
            exact ⟨v, List.mem_cons_of_mem _ hv, hvx⟩
          · -- `p'.1 > x > p.1` is impossible: steps raise `c` by at most one
            exfalso
            obtain ⟨c, y⟩ := p
            cases s with
            | H => simp only [Step.next, Option.some.injEq] at hs; subst hs; simp at hx hlt; omega
            | D => simp only [Step.next] at hs; split_ifs at hs; cases hs; simp at hx hlt; omega
            | V => simp only [Step.next] at hs; split_ifs at hs; cases hs; simp at hx hlt; omega

lemma verts_le_end_pf {n : ℕ} {ss : List Step} {p q v : ℕ × ℕ} (hr : run n p ss = some q)
    (hv : v ∈ verts n p ss) : v.1 ≤ q.1 ∧ v.2 ≤ q.2 := by
  obtain ⟨-, -, h3, -⟩ := split_at_pf hr hv
  have := run_pot_length_pf h3
  exact ⟨this.2.1, this.2.2⟩

lemma end_mem_verts_pf {n : ℕ} {ss : List Step} {p q : ℕ × ℕ} (hr : run n p ss = some q) :
    q ∈ verts n p ss := by
  rw [← verts_getLast_pf hr]; exact List.getLast_mem _

lemma start_mem_verts_pf (n : ℕ) (ss : List Step) (p : ℕ × ℕ) : p ∈ verts n p ss := by
  obtain ⟨tl, htl⟩ := NonCross.verts_cons n p ss
  rw [htl]; exact List.mem_cons_self

/-- **Compatibility.** Disjoint paths `s_y → e_a`, `s_{y'} → e_b` with `b ≤ a`: the second lies
  strictly above the first on every line `x ≤ b`. -/
theorem below_of_disjoint_pf {n y y' a b : ℕ} {P Q : List Step} (hP : IsPath n (0, y) (a, n) P)
    (hQ : IsPath n (0, y') (b, n) Q) (hba : b ≤ a)
    (hd : List.Disjoint (verts n (0, y) P) (verts n (0, y') Q)) :
    ∀ x h h', x ≤ b → (x, h) ∈ verts n (0, y) P → (x, h') ∈ verts n (0, y') Q → h < h' := by
  have hP' : ∀ x, 0 ≤ x → x ≤ b → ∃ v ∈ verts n (0, y) P, v.1 = x :=
    fun x _ hx => exists_vert_on_line_pf P _ _ hP x (Nat.zero_le _) (by simp; omega)
  have hQ' : ∀ x, 0 ≤ x → x ≤ b → ∃ v ∈ verts n (0, y') Q, v.1 = x :=
    fun x _ hx => exists_vert_on_line_pf Q _ _ hQ x (Nat.zero_le _) (by simpa using hx)
  rcases lem_noncross n (0, y) (0, y') P Q hd 0 b hP' hQ' with h | h
  · intro x hh hh' hx m1 m2
    exact h x (Nat.zero_le _) hx _ m1 _ m2 rfl rfl
  · exfalso
    obtain ⟨v, hv, hvx⟩ := hP' b (Nat.zero_le _) le_rfl
    have hend := end_mem_verts_pf hQ
    have h1 := h b (Nat.zero_le _) le_rfl v hv (b, n) hend hvx rfl
    have h2 := (verts_le_end_pf hP hv).2
    simp at h1 h2; omega


/-! ### Tail swap -/

lemma dropLast_lt_getLast_pf {α : Type*} {r : α → α → Prop} {l : List α} (hl : l.Pairwise r)
    (hne : l ≠ []) : ∀ u ∈ l.dropLast, r u (l.getLast hne) := by
  intro u hu
  have h := List.dropLast_append_getLast hne
  rw [← h, List.pairwise_append] at hl
  exact hl.2.2 u hu _ (by simp)

/-- All the data of splitting a valid path at a vertex `v`. -/
lemma split_facts_pf {n : ℕ} {ss : List Step} {p q v : ℕ × ℕ} (h : run n p ss = some q)
    (hv : v ∈ verts n p ss) :
    run n p (ss.take ((verts n p ss).idxOf v)) = some v ∧
    run n v (ss.drop ((verts n p ss).idxOf v)) = some q ∧
    verts n p ss = (verts n p (ss.take ((verts n p ss).idxOf v))).dropLast ++
      verts n v (ss.drop ((verts n p ss).idxOf v)) ∧
    (∀ u ∈ (verts n p (ss.take ((verts n p ss).idxOf v))).dropLast, pot_pf u < pot_pf v) ∧
    (∀ u ∈ verts n v (ss.drop ((verts n p ss).idxOf v)), pot_pf v ≤ pot_pf u) ∧
    (verts n p (ss.take ((verts n p ss).idxOf v))).dropLast.length = (verts n p ss).idxOf v ∧
    (ss.take ((verts n p ss).idxOf v)).length = (verts n p ss).idxOf v := by
  obtain ⟨h0, h1, h2, h3⟩ := split_at_pf h hv
  refine ⟨h1, h2, h3, ?_, (verts_chain_pf n _ v).2, ?_, ?_⟩
  · intro u hu
    have := dropLast_lt_getLast_pf (verts_chain_pf n (ss.take ((verts n p ss).idxOf v)) p).1
      (verts_ne_nil_pf _ _ _) u hu
    rwa [verts_getLast_pf h1] at this
  · rw [List.length_dropLast, verts_length_pf h1, List.length_take]; omega
  · rw [List.length_take]; omega

lemma idxOf_append_head_pf {α : Type*} [DecidableEq α] {A B : List α} {v : α} (hA : v ∉ A)
    (hB : B.head? = some v) : (A ++ B).idxOf v = A.length := by
  rw [List.idxOf_append_of_notMem hA]
  cases B with
  | nil => simp at hB
  | cons b B => simp only [List.head?_cons, Option.some.injEq] at hB; subst hB; simp

/-- Swap the initial segments (up to the common vertex `v`) of the paths `i` and `j`. -/
def swapAt_pf (n : ℕ) {ℓ : ℕ} (P : Fin ℓ → ℕ × List Step) (i j : Fin ℓ) (v : ℕ × ℕ) :
    Fin ℓ → ℕ × List Step :=
  Function.update (Function.update P i
    ((P j).1, (P j).2.take ((verts n (0, (P j).1) (P j).2).idxOf v) ++
      (P i).2.drop ((verts n (0, (P i).1) (P i).2).idxOf v)))
    j ((P i).1, (P i).2.take ((verts n (0, (P i).1) (P i).2).idxOf v) ++
      (P j).2.drop ((verts n (0, (P j).1) (P j).2).idxOf v))

section Swap

variable {n ℓ : ℕ} {P : Fin ℓ → ℕ × List Step} {i j : Fin ℓ} {v ei ej : ℕ × ℕ}

lemma swapAt_i_pf (hij : i ≠ j) : swapAt_pf n P i j v i =
    ((P j).1, (P j).2.take ((verts n (0, (P j).1) (P j).2).idxOf v) ++
      (P i).2.drop ((verts n (0, (P i).1) (P i).2).idxOf v)) := by
  simp [swapAt_pf, Function.update_of_ne hij]

lemma swapAt_j_pf : swapAt_pf n P i j v j =
    ((P i).1, (P i).2.take ((verts n (0, (P i).1) (P i).2).idxOf v) ++
      (P j).2.drop ((verts n (0, (P j).1) (P j).2).idxOf v)) := by
  simp [swapAt_pf]

lemma swapAt_other_pf {k : Fin ℓ} (hi : k ≠ i) (hj : k ≠ j) : swapAt_pf n P i j v k = P k := by
  simp [swapAt_pf, Function.update_of_ne hi, Function.update_of_ne hj]

lemma swapAt_fst_pf (hij : i ≠ j) (k : Fin ℓ) :
    (swapAt_pf n P i j v k).1 = (P (Equiv.swap i j k)).1 := by
  rcases eq_or_ne k i with rfl | hki
  · rw [swapAt_i_pf hij, Equiv.swap_apply_left]
  rcases eq_or_ne k j with rfl | hkj
  · rw [swapAt_j_pf, Equiv.swap_apply_right]
  · rw [swapAt_other_pf hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

variable (hi : run n (0, (P i).1) (P i).2 = some ei) (hj : run n (0, (P j).1) (P j).2 = some ej)
  (hij : i ≠ j) (hvi : v ∈ verts n (0, (P i).1) (P i).2) (hvj : v ∈ verts n (0, (P j).1) (P j).2)

include hi hj hij hvi hvj

lemma swapAt_run_i_pf : run n (0, (swapAt_pf n P i j v i).1) (swapAt_pf n P i j v i).2 = some ei := by
  rw [swapAt_i_pf hij]
  obtain ⟨a1, a2, -⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, -⟩ := split_facts_pf hj hvj
  simp only
  rw [run_append_of_pf b1, a2]

lemma swapAt_run_j_pf : run n (0, (swapAt_pf n P i j v j).1) (swapAt_pf n P i j v j).2 = some ej := by
  rw [swapAt_j_pf]
  obtain ⟨a1, a2, -⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, -⟩ := split_facts_pf hj hvj
  simp only
  rw [run_append_of_pf a1, b2]

lemma swapAt_verts_i_pf : verts n (0, (swapAt_pf n P i j v i).1) (swapAt_pf n P i j v i).2 =
    (verts n (0, (P j).1) ((P j).2.take ((verts n (0, (P j).1) (P j).2).idxOf v))).dropLast ++
      verts n v ((P i).2.drop ((verts n (0, (P i).1) (P i).2).idxOf v)) := by
  rw [swapAt_i_pf hij]
  obtain ⟨b1, -⟩ := split_facts_pf hj hvj
  simp only
  rw [verts_append_pf b1]

lemma swapAt_verts_j_pf : verts n (0, (swapAt_pf n P i j v j).1) (swapAt_pf n P i j v j).2 =
    (verts n (0, (P i).1) ((P i).2.take ((verts n (0, (P i).1) (P i).2).idxOf v))).dropLast ++
      verts n v ((P j).2.drop ((verts n (0, (P j).1) (P j).2).idxOf v)) := by
  rw [swapAt_j_pf]
  obtain ⟨a1, -⟩ := split_facts_pf hi hvi
  simp only
  rw [verts_append_pf a1]

/-- Membership in the swapped family: vertices before `v` (in potential) change paths. -/
lemma swapAt_mem_pf (u : ℕ × ℕ) (k : Fin ℓ) :
    u ∈ verts n (0, (swapAt_pf n P i j v k).1) (swapAt_pf n P i j v k).2 ↔
      u ∈ verts n (0, (P ((if pot_pf u < pot_pf v then Equiv.swap i j else Equiv.refl _) k)).1)
        (P ((if pot_pf u < pot_pf v then Equiv.swap i j else Equiv.refl _) k)).2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := split_facts_pf hj hvj
  have mi' := iff_of_eq (congrArg (fun l => u ∈ l) (swapAt_verts_i_pf hi hj hij hvi hvj))
  have mj' := iff_of_eq (congrArg (fun l => u ∈ l) (swapAt_verts_j_pf hi hj hij hvi hvj))
  have mi := iff_of_eq (congrArg (fun l => u ∈ l) a3)
  have mj := iff_of_eq (congrArg (fun l => u ∈ l) b3)
  simp only [List.mem_append] at mi mj mi' mj'
  have a4u := a4 u
  have a5u := a5 u
  have b4u := b4 u
  have b5u := b5 u
  by_cases hu : pot_pf u < pot_pf v
  · simp only [hu, ite_true]
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left, mi', mj]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · have := a5u h; omega
      · rintro (h | h)
        · exact Or.inl h
        · have := b5u h; omega
    rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right, mj', mi]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · have := b5u h; omega
      · rintro (h | h)
        · exact Or.inl h
        · have := a5u h; omega
    · rw [swapAt_other_pf hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp only [hu, ite_false, Equiv.refl_apply]
    rcases eq_or_ne k i with rfl | hki
    · rw [mi', mi]
      constructor
      · rintro (h | h)
        · have := b4u h; omega
        · exact Or.inr h
      · rintro (h | h)
        · have := a4u h; omega
        · exact Or.inr h
    rcases eq_or_ne k j with rfl | hkj
    · rw [mj', mj]
      constructor
      · rintro (h | h)
        · have := a4u h; omega
        · exact Or.inr h
      · rintro (h | h)
        · have := b4u h; omega
        · exact Or.inr h
    · rw [swapAt_other_pf hki hkj]

lemma swapAt_idx_i_pf : (verts n (0, (swapAt_pf n P i j v i).1) (swapAt_pf n P i j v i).2).idxOf v =
    (verts n (0, (P j).1) (P j).2).idxOf v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := split_facts_pf hj hvj
  rw [swapAt_verts_i_pf hi hj hij hvi hvj, idxOf_append_head_pf (fun h => lt_irrefl _ (b4 v h))
    (verts_head_pf _ _ _), b6]

lemma swapAt_idx_j_pf : (verts n (0, (swapAt_pf n P i j v j).1) (swapAt_pf n P i j v j).2).idxOf v =
    (verts n (0, (P i).1) (P i).2).idxOf v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := split_facts_pf hj hvj
  rw [swapAt_verts_j_pf hi hj hij hvi hvj, idxOf_append_head_pf (fun h => lt_irrefl _ (a4 v h))
    (verts_head_pf _ _ _), a6]

/-- The tail swap is an involution. -/
lemma swapAt_swapAt_pf : swapAt_pf n (swapAt_pf n P i j v) i j v = P := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := split_facts_pf hj hvj
  have e1 := swapAt_idx_i_pf hi hj hij hvi hvj
  have e2 := swapAt_idx_j_pf hi hj hij hvi hvj
  funext k
  rcases eq_or_ne k j with rfl | hkj
  · rw [swapAt_j_pf, e1, e2]
    rw [swapAt_i_pf hij, swapAt_j_pf]
    simp only
    rw [List.take_left' b7, List.drop_left' a7, List.take_append_drop]
  rcases eq_or_ne k i with rfl | hki
  · rw [swapAt_i_pf hij, e1, e2]
    rw [swapAt_i_pf hij, swapAt_j_pf]
    simp only
    rw [List.take_left' a7, List.drop_left' b7, List.take_append_drop]
  · rw [swapAt_other_pf hki hkj, swapAt_other_pf hki hkj]

lemma swapAt_weight_pf {R : Type*} [CommRing R] (w : ℕ → Bool → ℕ → R) :
    pathWeight w (0, (swapAt_pf n P i j v i).1) (swapAt_pf n P i j v i).2 *
      pathWeight w (0, (swapAt_pf n P i j v j).1) (swapAt_pf n P i j v j).2 =
    pathWeight w (0, (P i).1) (P i).2 * pathWeight w (0, (P j).1) (P j).2 := by
  obtain ⟨a1, a2, -⟩ := split_facts_pf hi hvi
  obtain ⟨b1, b2, -⟩ := split_facts_pf hj hvj
  rw [swapAt_i_pf hij, swapAt_j_pf]
  simp only
  rw [pathWeight_append_pf w b1, pathWeight_append_pf w a1]
  conv_rhs => rw [← List.take_append_drop ((verts n (0, (P i).1) (P i).2).idxOf v) (P i).2,
    ← List.take_append_drop ((verts n (0, (P j).1) (P j).2).idxOf v) (P j).2,
    pathWeight_append_pf w a1, pathWeight_append_pf w b1]
  ring

end Swap


/-! ### Families of paths and the sign-reversing involution -/

instance : Fintype Step := ⟨{Step.H, Step.D, Step.V}, fun s => by cases s <;> simp⟩

/-- All step lists of length `≤ k`. -/
def listsLE_pf : ℕ → Finset (List Step)
  | 0 => {[]}
  | k + 1 => insert [] ((univ ×ˢ listsLE_pf k).image fun p => p.1 :: p.2)

lemma mem_listsLE_pf : ∀ (k : ℕ) (ss : List Step), ss ∈ listsLE_pf k ↔ ss.length ≤ k
  | 0, ss => by simp [listsLE_pf]
  | k + 1, ss => by
      cases ss with
      | nil => simp [listsLE_pf]
      | cons s ss => simp [listsLE_pf, mem_listsLE_pf k]

instance (n : ℕ) (p q : ℕ × ℕ) (ss : List Step) : Decidable (IsPath n p q ss) := by
  unfold IsPath; infer_instance

/-- Paths `s_y → e_a` with `1 ≤ y`, as pairs (start height, steps). -/
def PS_pf (n a : ℕ) : Finset (ℕ × List Step) :=
  ((Icc 1 n) ×ˢ listsLE_pf (a + n)).filter fun p => IsPath n (0, p.1) (a, n) p.2

lemma mem_PS_pf {n a : ℕ} {p : ℕ × List Step} :
    p ∈ PS_pf n a ↔ 1 ≤ p.1 ∧ IsPath n (0, p.1) (a, n) p.2 := by
  simp only [PS_pf, mem_filter, mem_product, mem_Icc, mem_listsLE_pf]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    have := run_pot_length_pf h3
    simp only [pot_pf] at this
    exact ⟨⟨⟨h1, by omega⟩, by omega⟩, h3⟩

/-- Families of paths `P_i : s_{y_i} → e_{a_i}`. -/
def Fam_pf (n : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ × List Step) :=
  Fintype.piFinset fun i => PS_pf n (a i)

lemma mem_Fam_pf {n ℓ : ℕ} {a : Fin ℓ → ℕ} {P : Fin ℓ → ℕ × List Step} :
    P ∈ Fam_pf n a ↔ ∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (a i, n) (P i).2 := by
  simp [Fam_pf, Fintype.mem_piFinset, mem_PS_pf]

/-- Indices of the paths through `u`. -/
def idxSet_pf (n : ℕ) {ℓ : ℕ} (P : Fin ℓ → ℕ × List Step) (u : ℕ × ℕ) : Finset (Fin ℓ) :=
  univ.filter fun i => u ∈ verts n (0, (P i).1) (P i).2

/-- Vertices lying on at least two paths. -/
def Sset_pf (n : ℕ) {ℓ : ℕ} (P : Fin ℓ → ℕ × List Step) : Finset (ℕ × ℕ) :=
  (univ.biUnion fun i => (verts n (0, (P i).1) (P i).2).toFinset).filter
    fun u => 1 < (idxSet_pf n P u).card

lemma mem_Sset_pf {n ℓ : ℕ} {P : Fin ℓ → ℕ × List Step} {u : ℕ × ℕ} :
    u ∈ Sset_pf n P ↔ 1 < (idxSet_pf n P u).card := by
  simp only [Sset_pf, mem_filter, mem_biUnion, mem_univ, true_and, List.mem_toFinset,
    and_iff_right_iff_imp]
  intro h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (idxSet_pf n P u).card)
  exact ⟨i, (mem_filter.1 hi).2⟩

lemma Sset_eq_empty_iff_pf {n ℓ : ℕ} {P : Fin ℓ → ℕ × List Step} :
    Sset_pf n P = ∅ ↔ ∀ i j, i ≠ j →
      List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2) := by
  constructor
  · intro h i j hij u hu1 hu2
    have : u ∈ Sset_pf n P := by
      rw [mem_Sset_pf, Finset.one_lt_card]
      exact ⟨i, by simp [idxSet_pf, hu1], j, by simp [idxSet_pf, hu2], hij⟩
    rw [h] at this; simp at this
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_Sset_pf, Finset.one_lt_card] at hu
    obtain ⟨i, hi, j, hj, hij⟩ := hu
    exact h i j hij (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-- A canonical element of a nonempty set of vertices. -/
noncomputable def vmin_pf (S : Finset (ℕ × ℕ)) : ℕ × ℕ :=
  if h : S.Nonempty then Nat.unpair ((S.image fun v => Nat.pair v.1 v.2).min' (h.image _))
  else (0, 0)

lemma vmin_mem_pf {S : Finset (ℕ × ℕ)} (h : S.Nonempty) : vmin_pf S ∈ S := by
  rw [vmin_pf, dif_pos h]
  obtain ⟨v, hv, he⟩ := mem_image.1 ((S.image fun v => Nat.pair v.1 v.2).min'_mem (h.image _))
  rw [← he, Nat.unpair_pair]; exact hv

/-- Least element of a set of indices. -/
def minIdx_pf {ℓ : ℕ} (s : Finset (Fin ℓ)) : Option (Fin ℓ) :=
  if h : s.Nonempty then some (s.min' h) else none

lemma minIdx_mem_pf {ℓ : ℕ} {s : Finset (Fin ℓ)} {i : Fin ℓ} (h : minIdx_pf s = some i) : i ∈ s := by
  unfold minIdx_pf at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  rw [← h]; exact s.min'_mem hs

lemma minIdx_some_pf {ℓ : ℕ} {s : Finset (Fin ℓ)} (h : s.Nonempty) : ∃ i, minIdx_pf s = some i :=
  ⟨s.min' h, by simp [minIdx_pf, h]⟩

/-- The involution: swap the two lowest-indexed paths through the canonical common vertex. -/
noncomputable def swapFam_pf (n : ℕ) {ℓ : ℕ} (P : Fin ℓ → ℕ × List Step) : Fin ℓ → ℕ × List Step :=
  match minIdx_pf (idxSet_pf n P (vmin_pf (Sset_pf n P))) with
  | none => P
  | some i =>
    match minIdx_pf ((idxSet_pf n P (vmin_pf (Sset_pf n P))).erase i) with
    | none => P
    | some j => swapAt_pf n P i j (vmin_pf (Sset_pf n P))

section Invol

variable {n ℓ : ℕ} {a : Fin ℓ → ℕ} {P : Fin ℓ → ℕ × List Step}

lemma bad_data_pf (hS : (Sset_pf n P).Nonempty) :
    ∃ i j, i ≠ j ∧ vmin_pf (Sset_pf n P) ∈ verts n (0, (P i).1) (P i).2 ∧
      vmin_pf (Sset_pf n P) ∈ verts n (0, (P j).1) (P j).2 ∧
      minIdx_pf (idxSet_pf n P (vmin_pf (Sset_pf n P))) = some i ∧
      minIdx_pf ((idxSet_pf n P (vmin_pf (Sset_pf n P))).erase i) = some j := by
  have hv := mem_Sset_pf.1 (vmin_mem_pf hS)
  obtain ⟨i, hi⟩ := minIdx_some_pf (Finset.card_pos.1 (by omega) :
    (idxSet_pf n P (vmin_pf (Sset_pf n P))).Nonempty)
  have hi' := minIdx_mem_pf hi
  obtain ⟨j, hj⟩ := minIdx_some_pf (Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem hi']; omega) :
    ((idxSet_pf n P (vmin_pf (Sset_pf n P))).erase i).Nonempty)
  have hj' := minIdx_mem_pf hj
  rw [mem_erase] at hj'
  exact ⟨i, j, fun h => hj'.1 h.symm, (mem_filter.1 hi').2, (mem_filter.1 hj'.2).2, hi, hj⟩

variable {i j : Fin ℓ} {v ei ej : ℕ × ℕ}
  (hi : run n (0, (P i).1) (P i).2 = some ei) (hj : run n (0, (P j).1) (P j).2 = some ej)
  (hij : i ≠ j) (hvi : v ∈ verts n (0, (P i).1) (P i).2) (hvj : v ∈ verts n (0, (P j).1) (P j).2)

include hi hj hij hvi hvj

lemma swapAt_card_pf (u : ℕ × ℕ) :
    (idxSet_pf n (swapAt_pf n P i j v) u).card = (idxSet_pf n P u).card := by
  apply Finset.card_equiv (if pot_pf u < pot_pf v then Equiv.swap i j else Equiv.refl _)
  intro k
  simp only [idxSet_pf, mem_filter, mem_univ, true_and]
  exact swapAt_mem_pf hi hj hij hvi hvj u k

lemma swapAt_Sset_pf : Sset_pf n (swapAt_pf n P i j v) = Sset_pf n P := by
  ext u
  rw [mem_Sset_pf, mem_Sset_pf, swapAt_card_pf hi hj hij hvi hvj]

lemma swapAt_idxSet_pf : idxSet_pf n (swapAt_pf n P i j v) v = idxSet_pf n P v := by
  ext k
  simp only [idxSet_pf, mem_filter, mem_univ, true_and]
  have := swapAt_mem_pf hi hj hij hvi hvj v k
  simpa using this

end Invol

lemma swapFam_spec_pf {R : Type*} [CommRing R] (w : ℕ → Bool → ℕ → R) {n ℓ : ℕ} {a : Fin ℓ → ℕ}
    {P : Fin ℓ → ℕ × List Step} (hP : P ∈ Fam_pf n a) (hS : (Sset_pf n P).Nonempty) :
    ∃ i j, i ≠ j ∧ swapFam_pf n P = swapAt_pf n P i j (vmin_pf (Sset_pf n P)) ∧
      swapFam_pf n P ∈ Fam_pf n a ∧ Sset_pf n (swapFam_pf n P) = Sset_pf n P ∧
      swapFam_pf n (swapFam_pf n P) = P ∧
      (∀ k, (swapFam_pf n P k).1 = (P (Equiv.swap i j k)).1) ∧
      ∏ k, pathWeight w (0, (swapFam_pf n P k).1) (swapFam_pf n P k).2 =
        ∏ k, pathWeight w (0, (P k).1) (P k).2 := by
  obtain ⟨i, j, hij, hvi, hvj, hmi, hmj⟩ := bad_data_pf hS
  have hPi := (mem_Fam_pf.1 hP i).2
  have hPj := (mem_Fam_pf.1 hP j).2
  have e : swapFam_pf n P = swapAt_pf n P i j (vmin_pf (Sset_pf n P)) := by
    simp only [swapFam_pf, hmi, hmj]
  have eS := swapAt_Sset_pf hPi hPj hij hvi hvj
  have eI := swapAt_idxSet_pf hPi hPj hij hvi hvj
  refine ⟨i, j, hij, e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, mem_Fam_pf]
    intro k
    refine ⟨by rw [swapAt_fst_pf hij]; exact (mem_Fam_pf.1 hP _).1, ?_⟩
    rcases eq_or_ne k i with rfl | hki
    · exact swapAt_run_i_pf hPi hPj hij hvi hvj
    rcases eq_or_ne k j with rfl | hkj
    · exact swapAt_run_j_pf hPi hPj hij hvi hvj
    · rw [swapAt_other_pf hki hkj]; exact (mem_Fam_pf.1 hP k).2
  · rw [e, eS]
  · rw [e]
    have : swapFam_pf n (swapAt_pf n P i j (vmin_pf (Sset_pf n P))) =
        swapAt_pf n (swapAt_pf n P i j (vmin_pf (Sset_pf n P))) i j (vmin_pf (Sset_pf n P)) := by
      simp only [swapFam_pf, eS, eI, hmi, hmj]
    rw [this, swapAt_swapAt_pf hPi hPj hij hvi hvj]
  · intro k; rw [e, swapAt_fst_pf hij]
  · rw [e]
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), ← mul_assoc, ← mul_assoc,
      swapAt_weight_pf hPi hPj hij hvi hvj w]
    congr 1
    apply prod_congr rfl
    intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    rw [swapAt_other_pf hk.2 hk.1]

/-- Families with a common vertex cancel in pairs. -/
theorem bad_sum_zero_pf {R : Type*} [CommRing R] (n : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ)
    (w : ℕ → Bool → ℕ → R) :
    ∑ P ∈ (Fam_pf n a).filter (fun P => (Sset_pf n P).Nonempty),
      (eps_pf (List.ofFn fun k => (P k).1) : R) *
        ∏ k, pathWeight w (0, (P k).1) (P k).2 = 0 := by
  apply Finset.sum_involution (fun P _ => swapFam_pf n P)
  · intro P hP
    rw [mem_filter] at hP
    obtain ⟨i, j, hij, -, -, -, -, hst, hw⟩ := swapFam_spec_pf w hP.1 hP.2
    rw [hw]
    have : (fun k => (swapFam_pf n P k).1) = (fun k => (P k).1) ∘ Equiv.swap i j := by
      funext k; exact hst k
    rw [this, eps_pf_swap_tuple _ hij]
    push_cast; ring
  · intro P hP hne heq
    rw [mem_filter] at hP
    obtain ⟨i, j, hij, -, -, -, -, hst, -⟩ := swapFam_spec_pf w hP.1 hP.2
    apply hne
    have h1 := hst i
    rw [heq, Equiv.swap_apply_left] at h1
    rw [eps_pf_eq_zero (fun k => (P k).1) hij h1]
    simp
  · intro P hP
    rw [mem_filter] at hP ⊢
    obtain ⟨i, j, hij, -, hm, hS, -⟩ := swapFam_spec_pf w hP.1 hP.2
    exact ⟨hm, by rw [hS]; exact hP.2⟩
  · intro P hP
    rw [mem_filter] at hP
    obtain ⟨i, j, hij, -, -, -, hinv, -⟩ := swapFam_spec_pf w hP.1 hP.2
    exact hinv

end PathPf

namespace PathPf

/-! ### Column conditions and separation of consecutive row paths -/

/-- Column condition between two consecutive rows, in list form:
  `|v'_t| > |v_{t+1}| - [v_{t+1} primed]`. -/
def ColOK_pf (L L' : List (ℕ × Bool)) : Prop :=
  ∀ t, t < L'.length →
    (L.getD (t + 1) (0, false)).1 - (if (L.getD (t + 1) (0, false)).2 then 1 else 0) <
      (L'.getD t (0, false)).1

/-- `V'` lies strictly above `V` on the lines `x ≤ b`. -/
def Below_pf (V V' : List (ℕ × ℕ)) (b : ℕ) : Prop :=
  ∀ x h h', x ≤ b → (x, h) ∈ V → (x, h') ∈ V' → h < h'

/-- Facts on the row read off a path `s_y → e_a`. -/
lemma rowfacts_pf {n y a : ℕ} {F : List Step} (hy : 1 ≤ y) (hP : IsPath n (0, y) (a, n) F) :
    (OneRow.rowOfPath y F).length = a ∧
    (0 < a → (OneRow.rowOfPath y F).getD 0 (0, false) = (y, false)) ∧
    (∀ t, t < a → 1 ≤ ((OneRow.rowOfPath y F).getD t (0, false)).1 ∧
      ((OneRow.rowOfPath y F).getD t (0, false)).1 ≤ n) ∧
    (∀ t, t + 1 < a → ((OneRow.rowOfPath y F).getD t (0, false)).1 ≤
      ((OneRow.rowOfPath y F).getD (t + 1) (0, false)).1 -
        (if ((OneRow.rowOfPath y F).getD (t + 1) (0, false)).2 then 1 else 0)) ∧
    y ≤ n := by
  have hyn : y ≤ n := by have := run_pot_length_pf hP; simpa using this.2.2
  have hlen := OneRow.rowOfPath_length hP
  have hfill := OneRow.isRowFill_rowOfPath ⟨hy, hyn⟩ hP
  have hchain := (OneRow.rowChain_of_run F 0 y _ hP hyn).2
  refine ⟨hlen, ?_, ?_, ?_, hyn⟩
  · intro h0
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hfill.first h0
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hfill.range ⟨t, ht⟩
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have := (hchain t (by omega)).2
    split_ifs at this ⊢ <;> omega

lemma below_of_colOK_pf {n y y' a b : ℕ} {F F' : List Step} (hy : 1 ≤ y) (hy' : 1 ≤ y')
    (hP : IsPath n (0, y) (a, n) F) (hQ : IsPath n (0, y') (b, n) F') (hb : 1 ≤ b) (hba : b < a)
    (hc : ColOK_pf (OneRow.rowOfPath y F) (OneRow.rowOfPath y' F')) :
    Below_pf (verts n (0, y) F) (verts n (0, y') F') b := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := rowfacts_pf hy hP
  obtain ⟨q1, q2, q3, q4, q5⟩ := rowfacts_pf hy' hQ
  intro x h h' hx m1 m2
  rw [mem_verts_iff_pf F 0 y _ hP] at m1
  rw [mem_verts_iff_pf F' 0 y' _ hQ] at m2
  simp only [Nat.sub_zero] at m1 m2
  obtain ⟨-, -, -, m1⟩ := m1
  obtain ⟨-, -, m2, -⟩ := m2
  cases x with
  | zero =>
    have h0 := hc 0 (by omega)
    have h1 := p4 0 (by omega)
    simp only [hi_pf, lo_pf, p1, show 0 < a by omega, if_true, p2 (by omega)] at m1 m2
    rw [q2 (by omega)] at h0
    rw [p2 (by omega)] at h1
    simp at m1 h0 h1
    omega
  | succ t =>
    have h0 := hc t (by omega)
    simp only [hi_pf, lo_pf, p1, show t + 1 < a by omega, if_true] at m1 m2
    omega

lemma colOK_of_below_pf {n y y' a b : ℕ} {F F' : List Step} (hy : 1 ≤ y) (hy' : 1 ≤ y')
    (hP : IsPath n (0, y) (a, n) F) (hQ : IsPath n (0, y') (b, n) F') (hba : b < a)
    (hc : Below_pf (verts n (0, y) F) (verts n (0, y') F') b) :
    ColOK_pf (OneRow.rowOfPath y F) (OneRow.rowOfPath y' F') := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := rowfacts_pf hy hP
  obtain ⟨q1, q2, q3, q4, q5⟩ := rowfacts_pf hy' hQ
  intro t ht
  rw [q1] at ht
  have m1 : (t + 1, hi_pf n (OneRow.rowOfPath y F) (t + 1)) ∈ verts n (0, y) F := by
    rw [mem_verts_iff_pf F 0 y _ hP]
    refine ⟨Nat.zero_le _, by simp only [Nat.sub_zero]; omega, ?_, le_rfl⟩
    have := p4 t (by omega)
    simp only [Nat.sub_zero, hi_pf, lo_pf, p1, show t + 1 < a by omega, if_true]
    exact this
  have m2 : (t + 1, lo_pf y' (OneRow.rowOfPath y' F') (t + 1)) ∈ verts n (0, y') F' := by
    rw [mem_verts_iff_pf F' 0 y' _ hQ]
    refine ⟨Nat.zero_le _, by simp only [Nat.sub_zero]; omega, le_rfl, ?_⟩
    simp only [Nat.sub_zero, hi_pf, lo_pf, q1]
    by_cases h1 : t + 1 < b
    · simp only [h1, ↓reduceIte]; exact q4 t h1
    · simp only [h1, ↓reduceIte]; exact (q3 t ht).2
  have := hc (t + 1) _ _ (by omega) m1 m2
  simpa only [hi_pf, lo_pf, p1, show t + 1 < a by omega, if_true] using this

/-- Consecutive separation implies pairwise disjointness. -/
lemma disjoint_of_below_pf {n ℓ : ℕ} {a : Fin ℓ → ℕ} {P : Fin ℓ → ℕ × List Step}
    (hP : ∀ i, IsPath n (0, (P i).1) (a i, n) (P i).2) (ha : ∀ i j : Fin ℓ, i < j → a j < a i)
    (hb : ∀ i i' : Fin ℓ, i.val + 1 = i'.val →
      Below_pf (verts n (0, (P i).1) (P i).2) (verts n (0, (P i').1) (P i').2) (a i')) :
    ∀ i j, i ≠ j →
      List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2) := by
  have key : ∀ d (i j : Fin ℓ), i.val + d + 1 = j.val →
      Below_pf (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2) (a j) := by
    intro d
    induction d with
    | zero => intro i j hij; exact hb i j (by omega)
    | succ d ih =>
      intro i j hij
      have hk : j.val - 1 < ℓ := by omega
      have h1 := ih i ⟨j.val - 1, hk⟩ (by simp; omega)
      have h2 := hb ⟨j.val - 1, hk⟩ j (by simp; omega)
      have hlt : a j < a ⟨j.val - 1, hk⟩ := ha _ _ (Fin.lt_def.2 (by show j.val - 1 < j.val; omega))
      intro x h h' hx m1 m2
      obtain ⟨v, hv, hvx⟩ := exists_vert_on_line_pf _ _ _ (hP ⟨j.val - 1, hk⟩) x (Nat.zero_le _)
        (by simp; omega)
      obtain ⟨vx, vh⟩ := v
      simp only at hvx; subst hvx
      have := h1 vx h vh (by omega) m1 hv
      have := h2 vx vh h' hx hv m2
      omega
  have key' : ∀ i j : Fin ℓ, i < j →
      List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2) := by
    intro i j hij u hu1 hu2
    obtain ⟨ux, uh⟩ := u
    have hx := (verts_le_end_pf (hP j) hu2).1
    have hij' : i.val < j.val := hij
    have := key (j.val - i.val - 1) i j (by omega) ux uh uh hx hu1 hu2
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key' i j h
  · exact (key' j i h).symm


/-! ### Tableaux as families of rows -/

section Tab

variable {n ℓ : ℕ} {m : Fin ℓ → ℕ}

/-- Row `i` of a filling as a list of entries `(|v|, primed)`. -/
def rowL_pf (T : Filling n ℓ m) (i : Fin ℓ) : List (ℕ × Bool) :=
  List.ofFn fun t : Fin (m i) => (T.absv ⟨i, t⟩, T.pr ⟨i, t⟩)

lemma rowL_length_pf (T : Filling n ℓ m) (i : Fin ℓ) : (rowL_pf T i).length = m i := by
  simp [rowL_pf]

lemma rowL_getD_pf (T : Filling n ℓ m) (i : Fin ℓ) (t : ℕ) (h : t < m i) :
    (rowL_pf T i).getD t (0, false) = (T.absv ⟨i, ⟨t, h⟩⟩, T.pr ⟨i, ⟨t, h⟩⟩) := by
  simp [rowL_pf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]

lemma isRowFill_of_mstp_pf {T : Filling n ℓ m} (hT : IsMSTP T) (i : Fin ℓ) (h0 : 0 < m i) :
    IsRowFill n (T.absv ⟨i, ⟨0, h0⟩⟩) (m i) (fun t => (T.absv ⟨i, t⟩, T.pr ⟨i, t⟩)) where
  first h := by simp [hT.diag i h]
  range t := by
    have := (T ⟨i, t⟩).1.isLt
    simp only [Filling.absv]; omega
  mono t h := hT.row_mono i t h
  primed_once t t' htt' hp hp' := hT.primed_row i t t' t.2 t'.2 htt' hp hp'

/-- The path of a row. -/
def pathOfRow_pf (n : ℕ) (L : List (ℕ × Bool)) : ℕ × List Step :=
  ((L.headD (0, false)).1, OneRow.toPath n (L.headD (0, false)).1 L)

lemma pathOfRow_spec_pf {y : ℕ} {L L' : List (ℕ × Bool)} (hL : L = (y, false) :: L')
    (hy : 1 ≤ y) (hyn : y ≤ n) (hc : OneRow.RowChain n L) :
    (pathOfRow_pf n L).1 = y ∧ IsPath n (0, y) (L.length, n) (pathOfRow_pf n L).2 ∧
      OneRow.rowOfPath y (pathOfRow_pf n L).2 = L := by
  subst hL
  rw [OneRow.rowChain_cons] at hc
  obtain ⟨hrun, hrow⟩ := OneRow.toPath_spec n L' 1 y le_rfl hy hyn hc.1 hc.2
  have e : (pathOfRow_pf n ((y, false) :: L')).2 = Step.H :: OneRow.toPath n y L' := by
    simp [pathOfRow_pf, OneRow.toPath]
  refine ⟨rfl, ?_, ?_⟩
  · rw [e]
    show run n (0, y) _ = some _
    rw [OneRow.run_H, hrun]; simp; omega
  · rw [e, OneRow.rowOfPath, hrow]

/-- The filling read off a family of paths. -/
def tabOf_pf (n ℓ : ℕ) (m : Fin ℓ → ℕ) (P : Fin ℓ → ℕ × List Step) (hn : Fin ℓ → 0 < n) :
    Filling n ℓ m := fun u =>
  (⟨(((OneRow.rowOfPath (P u.1).1 (P u.1).2).getD u.2 (0, false)).1 - 1) % n,
      Nat.mod_lt _ (hn u.1)⟩,
    ((OneRow.rowOfPath (P u.1).1 (P u.1).2).getD u.2 (0, false)).2)

lemma rowL_tabOf_pf {P : Fin ℓ → ℕ × List Step} (hn : Fin ℓ → 0 < n)
    (hP : ∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (m i, n) (P i).2) (i : Fin ℓ) :
    rowL_pf (tabOf_pf n ℓ m P hn) i = OneRow.rowOfPath (P i).1 (P i).2 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := rowfacts_pf (hP i).1 (hP i).2
  apply List.ext_getElem
  · rw [rowL_length_pf, p1]
  · intro t h1 h2
    rw [rowL_length_pf] at h1
    have h3 := p3 t h1
    rw [List.getD_eq_getElem _ _ h2] at h3
    simp only [rowL_pf, List.getElem_ofFn, Filling.absv, Filling.pr, tabOf_pf]
    rw [List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (by omega)]
    ext
    · simp only; omega
    · rfl

lemma cd_le_of_colOK_pf {k k' : ℕ} {b b' : Bool} (hk : 1 ≤ k)
    (h : k - (if b then 1 else 0) < k') : code k b ≤ code k' b' ∧ (b = false → code k b < code k' b') := by
  cases b <;> cases b' <;> simp [code] at h ⊢ <;> omega

/-- `MST_P` in terms of rows and consecutive column conditions. -/
lemma mstp_iff_pf (hpos : ∀ i, 0 < m i) (hstr : ∀ i j : Fin ℓ, i < j → m j < m i)
    (T : Filling n ℓ m) :
    IsMSTP T ↔ (∀ i, IsRowFill n (T.absv ⟨i, ⟨0, hpos i⟩⟩) (m i)
        (fun t => (T.absv ⟨i, t⟩, T.pr ⟨i, t⟩))) ∧
      ∀ i i' : Fin ℓ, i.val + 1 = i'.val → ColOK_pf (rowL_pf T i) (rowL_pf T i') := by
  constructor
  · intro hT
    refine ⟨fun i => isRowFill_of_mstp_pf hT i (hpos i), ?_⟩
    intro i i' hii' t ht
    rw [rowL_length_pf] at ht
    have hlt : i < i' := Fin.lt_def.2 (by omega)
    have h1 : t + 1 < m i := by have := hstr i i' hlt; omega
    rw [rowL_getD_pf T i (t + 1) h1, rowL_getD_pf T i' t ht]
    have c1 := hT.col_mono i i' (t + 1) t h1 ht hii' (by omega)
    have c2 := hT.unprimed_col i i' (t + 1) t h1 ht hlt (by omega)
    have hk : 1 ≤ T.absv ⟨i, ⟨t + 1, h1⟩⟩ := by simp [Filling.absv]
    simp only [Filling.cd, code] at c1
    simp only
    rcases hb : T.pr ⟨i, ⟨t + 1, h1⟩⟩ <;> rcases hb' : T.pr ⟨i', ⟨t, ht⟩⟩ <;>
      simp only [hb, hb'] at c1 c2 ⊢ <;> simp at c1 c2 ⊢ <;> omega
  · rintro ⟨hrow, hcol⟩
    have colstep : ∀ (i i' : Fin ℓ) (t : ℕ) (ht : t < m i') (h1 : t + 1 < m i),
        i.val + 1 = i'.val →
        T.cd ⟨i, ⟨t + 1, h1⟩⟩ ≤ T.cd ⟨i', ⟨t, ht⟩⟩ ∧
          (T.pr ⟨i, ⟨t + 1, h1⟩⟩ = false → T.cd ⟨i, ⟨t + 1, h1⟩⟩ < T.cd ⟨i', ⟨t, ht⟩⟩) := by
      intro i i' t ht h1 hii'
      have := hcol i i' hii' t (by rw [rowL_length_pf]; exact ht)
      rw [rowL_getD_pf T i (t + 1) h1, rowL_getD_pf T i' t ht] at this
      exact cd_le_of_colOK_pf (by simp [Filling.absv]) this
    have cdmono : ∀ (d : ℕ) (i i' : Fin ℓ) (t t' : ℕ) (ht : t < m i) (ht' : t' < m i'),
        i.val + d = i'.val → i.val + t = i'.val + t' →
        T.cd ⟨i, ⟨t, ht⟩⟩ ≤ T.cd ⟨i', ⟨t', ht'⟩⟩ := by
      intro d
      induction d with
      | zero =>
        intro i i' t t' ht ht' h1 h2
        obtain rfl : i = i' := Fin.ext (by omega)
        obtain rfl : t = t' := by omega
        exact le_rfl
      | succ d ih =>
        intro i i' t t' ht ht' h1 h2
        have hk : i'.val - 1 < ℓ := by omega
        have hlt : m i' < m ⟨i'.val - 1, hk⟩ :=
          hstr _ _ (Fin.lt_def.2 (by show i'.val - 1 < i'.val; omega))
        have h3 : t' + 1 < m ⟨i'.val - 1, hk⟩ := by omega
        have s1 := ih i ⟨i'.val - 1, hk⟩ t (t' + 1) ht h3 (by simp; omega) (by simp; omega)
        have s2 := (colstep ⟨i'.val - 1, hk⟩ i' t' ht' h3 (by simp; omega)).1
        exact le_trans s1 s2
    refine ⟨fun i t h => (hrow i).mono t h, ?_, ?_, ?_, fun i h => ?_⟩
    · intro i i' t t' ht ht' h1 h2
      obtain rfl : t = t' + 1 := by omega
      exact (colstep i i' t' ht' ht h1).1
    · intro i t t' ht ht' htt' hp hp'
      exact (hrow i).primed_once ⟨t, ht⟩ ⟨t', ht'⟩ htt' hp hp'
    · intro i i' t t' ht ht' hlt h2 hp hp' heq
      have hlt' : i.val < i'.val := hlt
      have hk : i'.val - 1 < ℓ := by omega
      have hlt2 : m i' < m ⟨i'.val - 1, hk⟩ :=
        hstr _ _ (Fin.lt_def.2 (by show i'.val - 1 < i'.val; omega))
      have h3 : t' + 1 < m ⟨i'.val - 1, hk⟩ := by omega
      have s1 := cdmono (i'.val - 1 - i.val) i ⟨i'.val - 1, hk⟩ t (t' + 1) ht h3
        (by simp; omega) (by simp; omega)
      have s2 := hcol ⟨i'.val - 1, hk⟩ i' (by simp; omega) t' (by rw [rowL_length_pf]; exact ht')
      rw [rowL_getD_pf T _ (t' + 1) h3, rowL_getD_pf T i' t' ht'] at s2
      simp only [Filling.cd, code, hp] at s1
      simp only at s2
      rcases hb : T.pr ⟨⟨i'.val - 1, hk⟩, ⟨t' + 1, h3⟩⟩ <;>
        simp only [hb] at s1 s2 <;> simp at s1 s2 <;> omega
    · have := (hrow i).first h
      simpa using congrArg Prod.snd this

end Tab


section Core

variable {R : Type*} [CommRing R] {n ℓ : ℕ} {m : Fin ℓ → ℕ}

/-- Row data of a tableau: its path is valid and reads back the row. -/
lemma pathOfRow_tab_pf {T : Filling n ℓ m} (hT : IsMSTP T) (i : Fin ℓ) (h0 : 0 < m i) :
    (pathOfRow_pf n (rowL_pf T i)).1 = T.absv ⟨i, ⟨0, h0⟩⟩ ∧
    1 ≤ (pathOfRow_pf n (rowL_pf T i)).1 ∧
    IsPath n (0, (pathOfRow_pf n (rowL_pf T i)).1) (m i, n) (pathOfRow_pf n (rowL_pf T i)).2 ∧
    OneRow.rowOfPath (pathOfRow_pf n (rowL_pf T i)).1 (pathOfRow_pf n (rowL_pf T i)).2 =
      rowL_pf T i := by
  have hfill := isRowFill_of_mstp_pf hT i h0
  have hr := hfill.range ⟨0, h0⟩
  have hc := OneRow.rowChain_ofFn hfill
  obtain ⟨L', hL'⟩ : ∃ L', rowL_pf T i = (T.absv ⟨i, ⟨0, h0⟩⟩, false) :: L' := by
    obtain ⟨a', ha'⟩ : ∃ a', m i = a' + 1 := ⟨m i - 1, by omega⟩
    have h1 := rowL_getD_pf T i 0 h0
    have h2 := rowL_length_pf T i
    rw [hT.diag i h0] at h1
    cases hl : rowL_pf T i with
    | nil => rw [hl] at h2; simp at h2; omega
    | cons x L' => rw [hl] at h1; simp at h1; exact ⟨L', by rw [h1]⟩
  obtain ⟨s1, s2, s3⟩ := pathOfRow_spec_pf hL' hr.1 hr.2 hc
  rw [rowL_length_pf] at s2
  refine ⟨s1, by rw [s1]; exact hr.1, by rw [s1]; exact s2, by rw [s1]; exact s3⟩

lemma pathOfRow_rowOfPath_pf {y a : ℕ} {F : List Step} (hy : 1 ≤ y)
    (hP : IsPath n (0, y) (a, n) F) (ha : 0 < a) :
    pathOfRow_pf n (OneRow.rowOfPath y F) = (y, F) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := rowfacts_pf hy hP
  have hc := (OneRow.rowChain_of_run F 0 y _ hP p5).2
  obtain ⟨L', hL'⟩ : ∃ L', OneRow.rowOfPath y F = (y, false) :: L' := by
    have h1 := p2 ha
    cases hl : OneRow.rowOfPath y F with
    | nil => rw [hl] at p1; simp at p1; omega
    | cons x L' => rw [hl] at h1; simp at h1; exact ⟨L', by rw [h1]⟩
  obtain ⟨s1, s2, s3⟩ := pathOfRow_spec_pf hL' hy p5 hc
  rw [p1] at s2
  have := OneRow.rowOfPath_inj _ F 0 y _ s2 hP s3
  exact Prod.ext s1 this

/-- **Lemma 11, corrected.** Tableaux of a strict shape `m` (positive, strictly decreasing
  parts) ↔ families of pairwise vertex-disjoint paths `s_{y_i} → e_{m_i}` with `y_i ≥ 1`. -/
theorem bij_core_pf (w : ℕ → Bool → ℕ → R) (hpos : ∀ i, 0 < m i)
    (hstr : ∀ i j : Fin ℓ, i < j → m j < m i) :
    ∃ e : MSTP n ℓ m ≃
        {P : Fin ℓ → ℕ × List Step //
          (∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (m i, n) (P i).2) ∧
          ∀ i j, i ≠ j →
            List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2)},
      ∀ T, (∀ i, ((e T).1 i).1 = T.1.absv ⟨i, ⟨0, hpos i⟩⟩) ∧
        ∀ i, pathWeight w (0, ((e T).1 i).1) ((e T).1 i).2 =
          ∏ t : Fin (m i), w (T.1.absv ⟨i, t⟩) (T.1.pr ⟨i, t⟩) t := by
  classical
  have mem : ∀ T : Filling n ℓ m, T ∈ MSTP n ℓ m ↔ IsMSTP T := by
    intro T; simp [MSTP]
  -- forward map
  have fwd : ∀ T : Filling n ℓ m, IsMSTP T →
      (∀ i, 1 ≤ (pathOfRow_pf n (rowL_pf T i)).1 ∧
        IsPath n (0, (pathOfRow_pf n (rowL_pf T i)).1) (m i, n) (pathOfRow_pf n (rowL_pf T i)).2) ∧
      ∀ i j, i ≠ j → List.Disjoint
        (verts n (0, (pathOfRow_pf n (rowL_pf T i)).1) (pathOfRow_pf n (rowL_pf T i)).2)
        (verts n (0, (pathOfRow_pf n (rowL_pf T j)).1) (pathOfRow_pf n (rowL_pf T j)).2) := by
    intro T hT
    have hv : ∀ i, 1 ≤ (pathOfRow_pf n (rowL_pf T i)).1 ∧
        IsPath n (0, (pathOfRow_pf n (rowL_pf T i)).1) (m i, n) (pathOfRow_pf n (rowL_pf T i)).2 :=
      fun i => ⟨(pathOfRow_tab_pf hT i (hpos i)).2.1, (pathOfRow_tab_pf hT i (hpos i)).2.2.1⟩
    refine ⟨hv, ?_⟩
    apply disjoint_of_below_pf (a := m) (fun i => (hv i).2) hstr
    intro i i' hii'
    apply below_of_colOK_pf (hv i).1 (hv i').1 (hv i).2 (hv i').2 (hpos i')
      (hstr i i' (Fin.lt_def.2 (by omega)))
    rw [(pathOfRow_tab_pf hT i (hpos i)).2.2.2, (pathOfRow_tab_pf hT i' (hpos i')).2.2.2]
    exact ((mstp_iff_pf hpos hstr T).1 hT).2 i i' hii'
  -- backward map
  have bwd : ∀ (P : Fin ℓ → ℕ × List Step) (hn : Fin ℓ → 0 < n),
      (∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (m i, n) (P i).2) →
      (∀ i j, i ≠ j →
        List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2)) →
      IsMSTP (tabOf_pf n ℓ m P hn) := by
    intro P hn hP hd
    rw [mstp_iff_pf hpos hstr]
    have hrow := rowL_tabOf_pf hn hP
    refine ⟨fun i => ?_, fun i i' hii' => ?_⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := rowfacts_pf (hP i).1 (hP i).2
      have hfill := OneRow.isRowFill_rowOfPath ⟨(hP i).1, p5⟩ (hP i).2
      have e1 : ∀ t : Fin (m i), ((tabOf_pf n ℓ m P hn).absv ⟨i, t⟩, (tabOf_pf n ℓ m P hn).pr ⟨i, t⟩) =
          (OneRow.rowOfPath (P i).1 (P i).2)[t.1]'(by rw [p1]; exact t.2) := by
        intro t
        have := rowL_getD_pf (tabOf_pf n ℓ m P hn) i t t.2
        rw [hrow i, List.getD_eq_getElem _ _ (by rw [p1]; exact t.2)] at this
        exact this.symm
      have e2 : (tabOf_pf n ℓ m P hn).absv ⟨i, ⟨0, hpos i⟩⟩ = (P i).1 := by
        have := e1 ⟨0, hpos i⟩
        rw [hfill.first (hpos i)] at this
        exact congrArg Prod.fst this
      rw [e2, funext e1]
      exact hfill
    · rw [hrow i, hrow i']
      have hlt := hstr i i' (Fin.lt_def.2 (by omega))
      exact colOK_of_below_pf (hP i).1 (hP i').1 (hP i).2 (hP i').2 hlt
        (below_of_disjoint_pf (hP i).2 (hP i').2 hlt.le (hd i i' (fun h => by rw [h] at hii'; omega)))
  have hn_of : ∀ P : Fin ℓ → ℕ × List Step,
      (∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (m i, n) (P i).2) → Fin ℓ → 0 < n := by
    intro P hP i
    have := (rowfacts_pf (hP i).1 (hP i).2).2.2.2.2
    have := (hP i).1
    omega
  refine ⟨{
    toFun := fun T => ⟨fun i => pathOfRow_pf n (rowL_pf T.1 i), fwd T.1 ((mem T.1).1 T.2)⟩
    invFun := fun P => ⟨tabOf_pf n ℓ m P.1 (hn_of P.1 P.2.1),
      (mem _).2 (bwd P.1 (hn_of P.1 P.2.1) P.2.1 P.2.2)⟩
    left_inv := ?_
    right_inv := ?_ }, ?_⟩
  · rintro ⟨T, hT⟩
    have hT' := (mem T).1 hT
    apply Subtype.ext
    funext u
    obtain ⟨i, t⟩ := u
    have h1 := (pathOfRow_tab_pf hT' i (hpos i)).2.2.2
    have h2 := rowL_getD_pf T i t t.2
    have hlt := (T ⟨i, t⟩).1.isLt
    apply Prod.ext
    · apply Fin.ext
      show (((OneRow.rowOfPath (pathOfRow_pf n (rowL_pf T i)).1
        (pathOfRow_pf n (rowL_pf T i)).2).getD t (0, false)).1 - 1) % n = (T ⟨i, t⟩).1.val
      rw [h1, h2]
      simp only [Filling.absv, Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt hlt
    · show ((OneRow.rowOfPath (pathOfRow_pf n (rowL_pf T i)).1
        (pathOfRow_pf n (rowL_pf T i)).2).getD t (0, false)).2 = (T ⟨i, t⟩).2
      rw [h1, h2]
      rfl
  · rintro ⟨P, hP, hd⟩
    apply Subtype.ext
    funext i
    simp only
    rw [rowL_tabOf_pf _ hP i]
    exact pathOfRow_rowOfPath_pf (hP i).1 (hP i).2 (hpos i)
  · rintro ⟨T, hT⟩
    have hT' := (mem T).1 hT
    refine ⟨fun i => (pathOfRow_tab_pf hT' i (hpos i)).1, fun i => ?_⟩
    obtain ⟨s1, s2, s3, s4⟩ := pathOfRow_tab_pf hT' i (hpos i)
    simp only [Equiv.coe_fn_mk]
    rw [OneRow.pathWeight_eq w _ 0 _ (m i) (by rw [s4, rowL_length_pf])]
    apply prod_congr rfl
    intro t _
    have h2 := rowL_getD_pf T i t t.2
    rw [← s4, List.getD_eq_getElem _ _ (by rw [s4, rowL_length_pf]; exact t.2)] at h2
    rw [h2]
    simp

end Core


section Main

variable {R : Type*} [CommRing R] {n ℓ : ℕ} {m : Fin ℓ → ℕ}

/-- Sums over tableaux are sums over vertex-disjoint path families. -/
theorem good_sum_pf (w : ℕ → Bool → ℕ → R) (hpos : ∀ i, 0 < m i)
    (hstr : ∀ i j : Fin ℓ, i < j → m j < m i) (g : (Fin ℓ → ℕ) → R) :
    ∑ T ∈ MSTP n ℓ m, g (fun i => T.absv ⟨i, ⟨0, hpos i⟩⟩) *
        ∏ u, w (T.absv u) (T.pr u) (content u) =
      ∑ P ∈ (Fam_pf n m).filter (fun P => Sset_pf n P = ∅), g (fun i => (P i).1) *
        ∏ i, pathWeight w (0, (P i).1) (P i).2 := by
  obtain ⟨e, he⟩ := bij_core_pf (n := n) w hpos hstr
  refine Finset.sum_bij (fun T hT => (e ⟨T, hT⟩).1) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_filter, mem_Fam_pf, Sset_eq_empty_iff_pf]
    exact (e ⟨T, hT⟩).2
  · intro T hT T' hT' h
    have := e.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · intro P hP
    rw [mem_filter, mem_Fam_pf, Sset_eq_empty_iff_pf] at hP
    refine ⟨(e.symm ⟨P, hP⟩).1, (e.symm ⟨P, hP⟩).2, ?_⟩
    simp
  · intro T hT
    obtain ⟨h1, h2⟩ := he ⟨T, hT⟩
    congr 1
    · congr 1; funext i; exact (h1 i).symm
    · rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro i _
      rw [h2 i]
      rfl

/-- Vertex-disjoint families have strictly increasing starts. -/
lemma starts_strictMono_pf {P : Fin ℓ → ℕ × List Step} (hstr : ∀ i j : Fin ℓ, i < j → m j < m i)
    (hP : P ∈ Fam_pf n m) (hS : Sset_pf n P = ∅) : StrictMono fun i => (P i).1 := by
  intro i j hij
  rw [mem_Fam_pf] at hP
  rw [Sset_eq_empty_iff_pf] at hS
  exact below_of_disjoint_pf (hP i).2 (hP j).2 (hstr i j hij).le (hS i j hij.ne) 0 _ _
    (Nat.zero_le _) (start_mem_verts_pf _ _ _) (start_mem_verts_pf _ _ _)

/-- **Lindström–Gessel–Viennot / Stembridge step.** The tableau sum is the signed sum over
  *all* families of row paths. -/
theorem main_sum_pf (w : ℕ → Bool → ℕ → R) (hpos : ∀ i, 0 < m i)
    (hstr : ∀ i j : Fin ℓ, i < j → m j < m i) :
    ∑ T ∈ MSTP n ℓ m, ∏ u, w (T.absv u) (T.pr u) (content u) =
      ∑ P ∈ Fam_pf n m, (eps_pf (List.ofFn fun k => (P k).1) : R) *
        ∏ k, pathWeight w (0, (P k).1) (P k).2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Fam_pf n m) (fun P => (Sset_pf n P).Nonempty),
    bad_sum_zero_pf, zero_add]
  have := good_sum_pf (n := n) w hpos hstr (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  have hf : (Fam_pf n m).filter (fun P => ¬ (Sset_pf n P).Nonempty) =
      (Fam_pf n m).filter (fun P => Sset_pf n P = ∅) := by
    apply filter_congr; intro P _; exact Finset.not_nonempty_iff_eq_empty
  rw [hf]
  apply sum_congr rfl
  intro P hP
  rw [mem_filter] at hP
  rw [eps_pf_strictMono _ (starts_strictMono_pf hstr hP.1 hP.2)]
  simp

end Main

end PathPf

/-- **Lemma 11 (lem:bij).** Tableaux in `MST_P(μ, n)` ↔ families of pairwise vertex-disjoint
  paths `P_i : s_{y_i} → e_{μ_i}`, weight-preserving, with `y_1 < ⋯ < y_ℓ`.

  NOTE: false as stated (left as `sorry`). `Step.next` allows `H` at height `0`, so e.g. for
  `μ = (1)`, `n = 1` there are two families (`(0, [H, V])` and `(1, [H])`) but one tableau.
  The corrected statement, with `1 ≤ (P i).1`, is `PathPf.lem_bij_pf` below. -/
theorem lem_bij (n : ℕ) (μ : SP) (w : ℕ → Bool → ℕ → R) :
    ∃ e : SP.MSTPL n μ.parts ≃
        {P : Fin μ.len → ℕ × List Step //
          (∀ i, IsPath n (0, (P i).1) (μ.part i, n) (P i).2) ∧
          ∀ i j, i ≠ j →
            List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2)},
      ∀ T, StrictMono (fun i => ((e T).1 i).1) ∧
        ∏ i, pathWeight w (0, ((e T).1 i).1) ((e T).1 i).2 =
          ∏ u, w (T.1.absv u) (T.1.pr u) (content u) := by
  sorry

/-! ## Explicit entries (Remark after Theorem 7) and Proposition 12 -/

/-- `p_a(y)`: weight of the one-row tableaux of length `a` starting with `y`. -/
noncomputable def pRow (n a : ℕ) (w : ℕ → Bool → ℕ → R) (y : ℕ) : R :=
  ∑ T ∈ (SP.MSTPL n [a]).filter (fun T => ∀ h : 0 < a, T.absv ⟨⟨0, by simp⟩, ⟨0, by simpa using h⟩⟩ = y),
    ∏ u, w (T.absv u) (T.pr u) (content u)

/-! ### Assembly: `W` as a signed sum over path families, and the Pfaffian -/

namespace PathPf

section Assemble

variable {R : Type*} [CommRing R]

lemma pf_congr_pf (A A' : ℕ → ℕ → R) : ∀ (k : ℕ) (l : List ℕ), l.length = k →
    l.Pairwise (fun a b => A a b = A' a b) → pf A l = pf A' l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l hl hp
  match l with
  | [] => simp [pf]
  | [a] => simp [pf]
  | a :: b :: rest =>
    rw [pf_cons_cons_pf, pf_cons_cons_pf]
    rw [List.pairwise_cons] at hp
    apply sum_congr rfl
    intro j _
    rw [hp.1 _ (List.get_mem _ j)]
    congr 1
    exact ih rest.length (by simp at hl; omega) _
      (by rw [List.length_eraseIdx_of_lt j.2]; rfl) (hp.2.sublist (List.eraseIdx_sublist _ _))

lemma pf_two_pf (A : ℕ → ℕ → R) (a b : ℕ) : pf A [a, b] = A a b := by
  rw [pf_cons_cons_pf]; simp [pf]

lemma PS_le_pf {n a : ℕ} {p : ℕ × List Step} (hp : p ∈ PS_pf n a) : 1 ≤ p.1 ∧ p.1 ≤ n := by
  simp only [PS_pf, mem_filter, mem_product, mem_Icc] at hp
  exact hp.1.1

/-- Generating function of the paths `s_y → e_a`. -/
noncomputable def gfun_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) (a y : ℕ) : R :=
  ∑ p ∈ (PS_pf n a).filter (fun p => p.1 = y), pathWeight w (0, p.1) p.2

lemma gfun_zero_pf {n : ℕ} (w : ℕ → Bool → ℕ → R) (a : ℕ) {y : ℕ} (hy : ¬ (1 ≤ y ∧ y ≤ n)) :
    gfun_pf n w a y = 0 := by
  apply sum_eq_zero
  intro p hp
  rw [mem_filter] at hp
  have := PS_le_pf hp.1
  omega

/-- Row vectors: path generating functions, and the indicator of the top column for `a = 0`. -/
noncomputable def rho_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) (a : ℕ) (y : Fin (n + 2)) : R :=
  if a = 0 then (if y.val = n + 1 then 1 else 0) else gfun_pf n w a y

theorem fam_eq_Gf_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) (l : List ℕ) (hl : ∀ a ∈ l, a ≠ 0) :
    ∑ P ∈ Fam_pf n (fun i : Fin l.length => l.get i),
      (eps_pf (List.ofFn fun k => (P k).1) : R) * ∏ k, pathWeight w (0, (P k).1) (P k).2 =
    Gf_pf (n + 2) (rho_pf n w) l := by
  classical
  unfold Gf_pf
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ)
    (g := fun P : Fin l.length → ℕ × List Step =>
      (fun t => (⟨(P t).1 % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2))))
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro g _
  have hρ : ∀ t, rho_pf n w (l.get t) (g t) = ∑ p ∈ (PS_pf n (l.get t)).filter
      (fun p => p.1 = (g t).val), pathWeight w (0, p.1) p.2 := by
    intro t
    rw [rho_pf, if_neg (hl _ (List.get_mem _ t))]; rfl
  simp_rw [hρ]
  rw [Finset.prod_univ_sum, mul_sum]
  apply sum_congr
  · ext P
    simp only [mem_filter, Fam_pf, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ t
      refine ⟨h1 t, ?_⟩
      have := congrArg Fin.val (congrFun h2 t)
      simp only at this
      rw [Nat.mod_eq_of_lt (by have := PS_le_pf (h1 t); omega)] at this
      exact this
    · intro h
      refine ⟨fun t => (h t).1, ?_⟩
      funext t
      apply Fin.ext
      simp only
      rw [(h t).2, Nat.mod_eq_of_lt (g t).2]
  · intro P hP
    rw [Fintype.mem_piFinset] at hP
    have : (fun k => (P k).1) = fun t => ((g t : Fin (n + 2)) : ℕ) := by
      funext t; exact (mem_filter.1 (hP t)).2
    rw [this]

theorem W_eq_Gf_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) (l : List ℕ) (hs : l.Pairwise (· > ·))
    (hp : ∀ p ∈ l, 0 < p) : W n l w = Gf_pf (n + 2) (rho_pf n w) l := by
  rw [← fam_eq_Gf_pf n w l (fun a ha => (hp a ha).ne')]
  unfold W
  exact main_sum_pf w (fun i => hp _ (List.get_mem _ i))
    (fun i j hij => List.pairwise_iff_get.1 hs i j hij)

lemma rho_top_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) {a : ℕ} (ha : a ≠ 0) {y : Fin (n + 2)}
    (hy : y.val = n + 1) : rho_pf n w a y = 0 := by
  rw [rho_pf, if_neg ha]
  exact gfun_zero_pf w a (by omega)

theorem Gf_snoc_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) (l : List ℕ) (hl : ∀ a ∈ l, a ≠ 0) :
    Gf_pf (n + 2) (rho_pf n w) (l ++ [0]) = Gf_pf (n + 2) (rho_pf n w) l := by
  rw [Gf_pf_len (n + 2) _ (l ++ [0]) (k := l.length + 1) (by simp),
    Gf_pf_len (n + 2) _ l rfl]
  rw [← (Fin.snocEquiv fun _ => Fin (n + 2)).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro g _
  have hterm : ∀ x : Fin (n + 2),
      (eps_pf (List.ofFn fun t => (((Fin.snocEquiv fun _ => Fin (n + 2)) (x, g)) t : ℕ)) : R) *
        ∏ t : Fin (l.length + 1), rho_pf n w ((l ++ [0]).getD t 0)
          (((Fin.snocEquiv fun _ => Fin (n + 2)) (x, g)) t) =
      if x.val = n + 1 then (eps_pf (List.ofFn fun t => (g t : ℕ)) : R) *
        ∏ t : Fin l.length, rho_pf n w (l.getD t 0) (g t) else 0 := by
    intro x
    rw [Fin.prod_univ_castSucc]
    have h1 : ∀ t : Fin l.length, (l ++ [0]).getD (t.castSucc : Fin (l.length + 1)) 0 =
        l.getD t 0 := by
      intro t
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left t.2]
    have h2 : (l ++ [0]).getD ((Fin.last l.length : Fin (l.length + 1)) : ℕ) 0 = 0 := by
      simp [List.getD_eq_getElem?_getD]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, h1, h2]
    split_ifs with hx
    · rw [rho_pf, if_pos rfl, if_pos hx, mul_one]
      by_cases hg : ∃ t, (g t).val = n + 1
      · obtain ⟨t, ht⟩ := hg
        have hz : ∏ t : Fin l.length, rho_pf n w (l.getD t 0) (g t) = 0 := by
          apply prod_eq_zero (mem_univ t)
          apply rho_top_pf n w _ ht
          apply hl
          rw [List.getD_eq_getElem _ _ t.2]
          exact List.getElem_mem _
        rw [hz, mul_zero, mul_zero]
      · congr 2
        rw [List.ofFn_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
        rw [eps_pf_append_single]
        have : ((List.ofFn fun t => ((g t : Fin (n + 2)) : ℕ)).map
            fun y => sgn_pf y (x : ℕ)).prod = 1 := by
          apply List.prod_eq_one
          intro z hz
          rw [List.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          rw [List.mem_ofFn] at hy
          obtain ⟨t, rfl⟩ := hy
          apply sgn_pf_of_lt
          have := (g t).2
          have : (g t).val ≠ n + 1 := fun h => hg ⟨t, h⟩
          omega
        rw [this, mul_one]
    · rw [rho_pf, if_pos rfl, if_neg hx, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 2))]
  · simp
  · intro x _ hx
    rw [if_neg (fun h => hx (Fin.ext h))]
  · intro h; exact absurd (mem_univ _) h

/-- The entries of the Pfaffian are the bilinear form `Q` of the row vectors. -/
theorem W2_eq_Qf_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) {a b : ℕ} (hab : b < a) :
    W2 n w a b = Qf_pf (n + 2) (rho_pf n w) a b := by
  unfold W2
  split_ifs with hb
  · subst hb
    rw [W_eq_Gf_pf n w [a] (List.pairwise_singleton _ _)
        (fun p hp => by rw [List.mem_singleton] at hp; omega),
      ← Gf_snoc_pf n w [a] (fun p hp => by rw [List.mem_singleton] at hp; omega),
      ← pf_Qf_pf (n + 2) _ 2 _ rfl rfl]
    exact pf_two_pf _ _ _
  · rw [W_eq_Gf_pf n w [a, b] (List.pairwise_pair.2 hab)
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; omega),
      ← pf_Qf_pf (n + 2) _ 2 _ rfl rfl]
    exact pf_two_pf _ _ _

lemma padEven_even_pf (l : List ℕ) : (padEven l).length % 2 = 0 := by
  unfold padEven
  split_ifs with h
  · rw [List.length_append, List.length_singleton]; omega
  · omega

theorem thm_pf_core_pf (n : ℕ) (μ : SP) (w : ℕ → Bool → ℕ → R) :
    W n μ.parts w = pfParts (W2 n w) μ.parts := by
  have hpos0 : ∀ a ∈ μ.parts, a ≠ 0 := fun a ha => (μ.pos a ha).ne'
  have hpw : (padEven μ.parts).Pairwise (· > ·) := by
    unfold padEven
    split_ifs
    · rw [List.pairwise_append]
      exact ⟨μ.strict, by simp, fun a ha b hb => by simp at hb; subst hb; exact μ.pos a ha⟩
    · exact μ.strict
  unfold pfParts
  simp only
  set p := padEven μ.parts with hp
  -- entries
  have h1 : pf (fun i j => W2 n w (p.getD i 0) (p.getD j 0)) (List.range p.length) =
      pf (Qf_pf (n + 2) fun i => rho_pf n w (p.getD i 0)) (List.range p.length) := by
    apply pf_congr_pf _ _ _ _ rfl
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range]
    rw [W2_eq_Qf_pf n w]
    · rfl
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact List.pairwise_iff_getElem.1 hpw i j hi hj hij
  rw [h1, pf_Qf_pf _ _ _ _ rfl (by rw [List.length_range]; exact padEven_even_pf _)]
  -- back to the list of parts
  have h2 : Gf_pf (n + 2) (fun i => rho_pf n w (p.getD i 0)) (List.range p.length) =
      Gf_pf (n + 2) (rho_pf n w) p := by
    rw [Gf_pf_len _ _ (List.range p.length) (k := p.length) (by simp), Gf_pf_len _ _ p rfl]
    apply sum_congr rfl; intro g _
    congr 1
    apply prod_congr rfl; intro t _
    simp [List.getD_eq_getElem?_getD]
  rw [h2, W_eq_Gf_pf n w μ.parts μ.strict μ.pos]
  rw [hp]
  unfold padEven
  split_ifs
  · rw [Gf_snoc_pf n w _ hpos0]
  · rfl


/-- `p_a(y)` is the generating function of the paths `s_y → e_a`. -/
theorem pRow_eq_gfun_pf (n : ℕ) (w : ℕ → Bool → ℕ → R) {a : ℕ} (ha : 0 < a) (y : ℕ) :
    pRow n a w y = gfun_pf n w a y := by
  classical
  haveI : Subsingleton (Fin [a].length) := inferInstanceAs (Subsingleton (Fin 1))
  have hpos : ∀ i : Fin [a].length, 0 < [a].get i := by
    intro i; have := List.get_mem [a] i; rw [List.mem_singleton] at this; rw [this]; exact ha
  have hstr : ∀ i j : Fin [a].length, i < j → [a].get j < [a].get i := by
    intro i j hij; exact absurd (Subsingleton.elim i j) hij.ne
  let i0 : Fin [a].length := ⟨0, by simp⟩
  have key := good_sum_pf (n := n) w hpos hstr (fun s => if s i0 = y then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at key
  rw [← sum_filter, ← sum_filter] at key
  have hL : pRow n a w y = ∑ T ∈ (MSTP n [a].length fun i => [a].get i).filter
      (fun T => T.absv ⟨i0, ⟨0, hpos i0⟩⟩ = y), ∏ u, w (T.absv u) (T.pr u) (content u) := by
    unfold pRow
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro T _
    exact ⟨fun h => h ha, fun h _ => h⟩
  rw [hL, key]
  unfold gfun_pf
  refine Finset.sum_bij (fun P _ => P i0) ?_ ?_ ?_ ?_
  · intro P hP
    simp only [mem_filter, mem_Fam_pf] at hP ⊢
    exact ⟨mem_PS_pf.2 (hP.1.1 i0), hP.2⟩
  · intro P _ P' _ h
    funext i; rw [Subsingleton.elim i i0]; exact h
  · intro p hp
    rw [mem_filter, mem_PS_pf] at hp
    refine ⟨fun _ => p, ?_, rfl⟩
    simp only [mem_filter, mem_Fam_pf]
    refine ⟨⟨fun i => by rw [Subsingleton.elim i i0]; exact hp.1, ?_⟩, hp.2⟩
    rw [Sset_eq_empty_iff_pf]
    intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro P _
    exact Fintype.prod_eq_single i0 (fun j hj => absurd (Subsingleton.elim j i0) hj)

theorem W_one_pf (n a : ℕ) (ha : 0 < a) (w : ℕ → Bool → ℕ → R) :
    W n [a] w = ∑ y ∈ Icc 1 n, pRow n a w y := by
  classical
  unfold W pRow
  have hc : (0 : ℕ) < [a].get ⟨0, by simp⟩ := by simpa using ha
  rw [← Finset.sum_fiberwise_of_maps_to (t := Icc 1 n)
    (g := fun T : Filling n [a].length (fun i => [a].get i) => T.absv ⟨⟨0, by simp⟩, ⟨0, hc⟩⟩)]
  · apply sum_congr rfl
    intro y _
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro T _
    exact ⟨fun h _ => h, fun h => h ha⟩
  · intro T _
    have := (T ⟨⟨0, by simp⟩, ⟨0, hc⟩⟩).1.isLt
    simp only [mem_Icc, Filling.absv]; omega

lemma sum_fin_Icc_pf (n : ℕ) (F : ℕ → R) (hF : ∀ y, ¬ (1 ≤ y ∧ y ≤ n) → F y = 0) :
    ∑ x : Fin (n + 2), F x = ∑ y ∈ Icc 1 n, F y := by
  rw [Fin.sum_univ_eq_sum_range F (n + 2)]
  symm
  apply sum_subset
  · intro y hy; rw [mem_Icc] at hy; rw [mem_range]; omega
  · intro y _ hy; rw [mem_Icc] at hy; exact hF y hy

theorem W_two_pf (n a b : ℕ) (hab : b < a) (hb : 1 ≤ b) (w : ℕ → Bool → ℕ → R) :
    W n [a, b] w = ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n,
      if y < y' then pRow n a w y * pRow n b w y' - pRow n a w y' * pRow n b w y else 0 := by
  have h1 : W n [a, b] w = W2 n w a b := by unfold W2; rw [if_neg (by omega)]
  have hra : ∀ x : Fin (n + 2), rho_pf n w a x = pRow n a w x := by
    intro x; rw [rho_pf, if_neg (by omega), pRow_eq_gfun_pf n w (by omega)]
  have hrb : ∀ x : Fin (n + 2), rho_pf n w b x = pRow n b w x := by
    intro x; rw [rho_pf, if_neg (by omega), pRow_eq_gfun_pf n w (by omega)]
  have hza : ∀ y, ¬ (1 ≤ y ∧ y ≤ n) → pRow n a w y = 0 := fun y hy => by
    rw [pRow_eq_gfun_pf n w (by omega)]; exact gfun_zero_pf w a hy
  have hzb : ∀ y, ¬ (1 ≤ y ∧ y ≤ n) → pRow n b w y = 0 := fun y hy => by
    rw [pRow_eq_gfun_pf n w (by omega)]; exact gfun_zero_pf w b hy
  rw [h1, W2_eq_Qf_pf n w hab]
  unfold Qf_pf
  simp_rw [hra, hrb]
  rw [sum_fin_Icc_pf n (fun x => ∑ y : Fin (n + 2), (sgn_pf x y : R) * pRow n a w x * pRow n b w y)
    (fun x hx => by simp [hza x hx])]
  have hin : ∀ x : ℕ, ∑ y : Fin (n + 2), (sgn_pf x y : R) * pRow n a w x * pRow n b w y =
      ∑ y ∈ Icc 1 n, (sgn_pf x y : R) * pRow n a w x * pRow n b w y := fun x =>
    sum_fin_Icc_pf n (fun y => (sgn_pf x y : R) * pRow n a w x * pRow n b w y)
      (fun y hy => by simp [hzb y hy])
  simp_rw [hin]
  have hsplit : ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n,
      (if y < y' then pRow n a w y * pRow n b w y' - pRow n a w y' * pRow n b w y else 0) =
      ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n, (if y < y' then pRow n a w y * pRow n b w y' else 0) -
      ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n, (if y' < y then pRow n a w y * pRow n b w y' else 0) := by
    have hc : ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n,
        (if y' < y then pRow n a w y * pRow n b w y' else 0) =
        ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n, (if y < y' then pRow n a w y' * pRow n b w y else 0) :=
      Finset.sum_comm
    rw [hc, ← sum_sub_distrib]
    apply sum_congr rfl; intro y _
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro y' _
    split_ifs <;> simp
  rw [hsplit, ← sum_sub_distrib]
  apply sum_congr rfl; intro y _
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro y' _
  unfold sgn_pf
  split_ifs <;> first | omega | (push_cast; ring)

/-- **Lemma 11 with the missing hypothesis `1 ≤ y_i`** (the formal `lem_bij` allows paths
  starting at height `0`, which are not rows of tableaux). -/
theorem lem_bij_pf (n : ℕ) (μ : SP) (w : ℕ → Bool → ℕ → R) :
    ∃ e : SP.MSTPL n μ.parts ≃
        {P : Fin μ.len → ℕ × List Step //
          (∀ i, 1 ≤ (P i).1 ∧ IsPath n (0, (P i).1) (μ.part i, n) (P i).2) ∧
          ∀ i j, i ≠ j →
            List.Disjoint (verts n (0, (P i).1) (P i).2) (verts n (0, (P j).1) (P j).2)},
      ∀ T, StrictMono (fun i => ((e T).1 i).1) ∧
        ∏ i, pathWeight w (0, ((e T).1 i).1) ((e T).1 i).2 =
          ∏ u, w (T.1.absv u) (T.1.pr u) (content u) := by
  have hpos : ∀ i : Fin μ.parts.length, 0 < μ.parts.get i := fun i => μ.pos _ (List.get_mem _ i)
  have hstr : ∀ i j : Fin μ.parts.length, i < j → μ.parts.get j < μ.parts.get i :=
    fun i j hij => List.pairwise_iff_get.1 μ.strict i j hij
  have hpart : ∀ i : Fin μ.parts.length, μ.part i = μ.parts.get i := by
    intro i; simp [SP.part, List.getD_eq_getElem?_getD]
  obtain ⟨e, he⟩ := bij_core_pf (n := n) w hpos hstr
  refine ⟨e.trans (Equiv.subtypeEquivRight fun P => ?_), ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, by rw [hpart i]; exact (h1 i).2⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, by rw [← hpart i]; exact (h1 i).2⟩, h2⟩
  · intro T
    have hmem := (e T).2
    refine ⟨?_, ?_⟩
    · exact starts_strictMono_pf (m := fun i : Fin μ.parts.length => μ.parts.get i) hstr
        (mem_Fam_pf.2 hmem.1) (Sset_eq_empty_iff_pf.2 hmem.2)
    · rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro i _
      exact (he T).2 i

end Assemble

end PathPf

/-- **Theorem 7 (thm:pf).** Content-weighted Schur Pfaffian. Proof in the note:
  the bijection `lem_bij_pf`, the tail-swap cancellation `bad_sum_zero_pf` (Stembridge /
  Lindström–Gessel–Viennot) and the minor summation `pf_Qf_pf`. -/
theorem thm_pf (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (w : ℕ → Bool → ℕ → R) :
    W n μ.parts w = pfParts (W2 n w) μ.parts :=
  PathPf.thm_pf_core_pf n μ w

/-- **Corollary 8 (cor:pf).** `|SOOT(λ/μ)| = Pf[|SOOT(λ/(μ_i, μ_j))|]`. -/
theorem cor_pf (la μ : SP) (h : μ.Subset la) :
    (SP.sootCard la μ : ℤ) = pfParts (fun a b => (SP.T la a b : ℤ)) μ.parts := by
  unfold SP.sootCard
  rw [← W_flag_eq_soot la μ.parts, thm_pf la.len μ h.1 (flagWeight la)]
  congr 1
  funext a b
  unfold W2 SP.T SP.R
  split_ifs with hb ha
  · subst ha; rw [W_flag_eq_soot, soot_zero_card]
  · rw [W_flag_eq_soot]
  · rw [W_flag_eq_soot]

/-- `W_{(a)} = ∑_y p_a(y)` and `W_{(a,b)} = ∑_{y<y'} (p_a(y)p_b(y') - p_a(y')p_b(y))`. -/
theorem W_explicit (n a b : ℕ) (hab : b < a) (hb : 1 ≤ b) (w : ℕ → Bool → ℕ → R) :
    W n [a] w = ∑ y ∈ Icc 1 n, pRow n a w y ∧
      W n [a, b] w = ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n,
        if y < y' then pRow n a w y * pRow n b w y' - pRow n a w y' * pRow n b w y else 0 :=
  ⟨PathPf.W_one_pf n a (by omega) w, PathPf.W_two_pf n a b hab hb w⟩

end ShiftedOOF
