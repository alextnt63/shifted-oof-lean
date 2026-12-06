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

/-- **Theorem 7 (thm:pf).** Content-weighted Schur Pfaffian. Proof in the note:
  `lem_bij` + Stembridge's theorem (not formalized) on the reversed graph `Γ_n`. -/
theorem thm_pf (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (w : ℕ → Bool → ℕ → R) :
    W n μ.parts w = pfParts (W2 n w) μ.parts := by
  sorry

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

/-- **Lemma 11 (lem:bij).** Tableaux in `MST_P(μ, n)` ↔ families of pairwise vertex-disjoint
  paths `P_i : s_{y_i} → e_{μ_i}`, weight-preserving, with `y_1 < ⋯ < y_ℓ`. -/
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

/-- `W_{(a)} = ∑_y p_a(y)` and `W_{(a,b)} = ∑_{y<y'} (p_a(y)p_b(y') - p_a(y')p_b(y))`. -/
theorem W_explicit (n a b : ℕ) (hab : b < a) (hb : 1 ≤ b) (w : ℕ → Bool → ℕ → R) :
    W n [a] w = ∑ y ∈ Icc 1 n, pRow n a w y ∧
      W n [a, b] w = ∑ y ∈ Icc 1 n, ∑ y' ∈ Icc 1 n,
        if y < y' then pRow n a w y * pRow n b w y' - pRow n a w y' * pRow n b w y else 0 := by
  sorry

end ShiftedOOF
