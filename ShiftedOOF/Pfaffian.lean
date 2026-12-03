import ShiftedOOF.Basic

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

/-- **Lemma 9 (lem:onerow).** Paths `s_y → e_a` ↔ one-row fillings, weight-preserving. -/
theorem lem_onerow (n y a : ℕ) (hy : 1 ≤ y ∧ y ≤ n) (ha : 1 ≤ a) (w : ℕ → Bool → ℕ → R) :
    ∃ e : {ss // IsPath n (0, y) (a, n) ss} ≃ {v : Fin a → ℕ × Bool // IsRowFill n y a v},
      ∀ p, pathWeight w (0, y) p.1 = ∏ t, w ((e p).1 t).1 ((e p).1 t).2 t := by
  sorry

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
  sorry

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
