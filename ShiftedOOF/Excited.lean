import ShiftedOOF.MultiVar
import ShiftedOOF.Staircase

set_option linter.style.header false

/-!
# §7. Comparison with Naruse's excited diagrams

Excited diagrams are encoded by Konvalinka's arrays `F` (Ko, §4): `F(u)` is the number of
diagonal steps the cell `u` of `μ` has moved. A diagonal step `(i,t) ↦ (i+1,t)` keeps the
content, so the moved cell is `(i + F(u), t)`.

*External input:* that type B / type D excited diagrams are exactly these arrays (with even
diagonal in type D) is Konvalinka's encoding, used as the definition here.

The map `Φ` and everything built on it is in `Phi.lean`.
-/

namespace ShiftedOOF

open Finset

/-- Konvalinka arrays on the cells of `μ` (values `< ℓ(λ)`), type B: weakly increasing along
  rows and columns, and `λ_{i + F(i,t)} > t`. -/
structure IsBArray (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :
    Prop where
  row_mono : ∀ (i : Fin μ.parts.length) (t : ℕ) (h : t + 1 < μ.parts.get i),
    F ⟨i, ⟨t, by beta_reduce; omega⟩⟩ ≤ F ⟨i, ⟨t + 1, h⟩⟩
  col_mono : ∀ (i i' : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i)
    (ht' : t' < μ.parts.get i'), i.val + 1 = i'.val → i.val + t = i'.val + t' →
    F ⟨i, ⟨t, ht⟩⟩ ≤ F ⟨i', ⟨t', ht'⟩⟩
  fits : ∀ u, u.1.val + (F u).val < la.len ∧ u.2.val < la.part (u.1.val + (F u).val)

open Classical in
/-- `E^B(λ/μ)`. -/
noncomputable def EB (la μ : SP) :
    Finset (Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :=
  univ.filter (IsBArray la μ)

open Classical in
/-- `E^D(λ/μ)`: type B arrays with even diagonal entries. -/
noncomputable def ED (la μ : SP) :
    Finset (Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :=
  (EB la μ).filter fun F => ∀ u, u.2.val = 0 → Even (F u).val

/-- The cells of the excited diagram of an array. -/
def diagram {la μ : SP} (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :
    Finset (ℕ × ℕ) :=
  univ.image fun u => (u.1.val + (F u).val, u.2.val)

/-- Number of rows of `λ` meeting column `J` (paper coordinates, 1-based). -/
def rowsMeeting (la : SP) (J : ℕ) : ℕ :=
  ((Finset.range la.len).filter fun k => k + 1 ≤ J ∧ J ≤ k + la.part k).card

/-- Type B weighted hook length `h^B(u; z)` of `u = (i, t)`, paper `(I, J) = (i+1, i+1+t)`
  (note, §7): `a_{λ_I+1}` on the diagonal, `a_{λ_I+1} + a_{λ_J+1}` for `I < J ≤ ℓ(λ)`, and
  `z[J - r, λ_I - 1]` for `J > ℓ(λ)`, where `r` is the number of rows meeting column `J`. -/
noncomputable def hB (la : SP) (u : ℕ × ℕ) : ZField :=
  let I := u.1 + 1
  let J := u.1 + 1 + u.2
  if u.2 = 0 then az (la.part (I - 1) + 1)
  else if J ≤ la.len then az (la.part (I - 1) + 1) + az (la.part (J - 1) + 1)
  else zI (J - rowsMeeting la J) (la.part (I - 1))

/-- **Theorem 21 (thm:bridge).** Bridges to types B and D. Proof in the note: type B from the
  localization formulas of Ikeda–Naruse [IN, Thms 3(2), 4(2)], type D from the skew hook
  formula of Naruse–Okada [NO, Cor. 5.4] (both cited), with `theorem_B`, `ivanov_diag` and
  `prop_hooks`. -/
theorem thm_bridge (la μ : SP) (h : μ.Subset la) :
    ∏ u ∈ SP.cells la, hB la u = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) ∧
      ∑ F ∈ EB la μ, ∏ u ∈ diagram F, hB la u = numB la μ ∧
      ∑ F ∈ ED la μ, ∏ u ∈ diagram F, zS (SP.hookCells la u) = numB la μ := by
  sorry

/-- **Proposition 22 (prop:EDEB).** `|E^D| ≤ |E^B|` (with the array encoding: a subset). -/
theorem prop_EDEB (la μ : SP) : (ED la μ).card ≤ (EB la μ).card :=
  card_filter_le _ _

/-- **Lemma (lem:diag)(a).** Adjacent cells with the same `|T| = k`: a right neighbour holds
  an unprimed `k`; the cell directly above holds `k'`. Above `(i+1, t)` is `(i, t+1)`. -/
theorem lem_diag_a {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) :
    (∀ (i : Fin μ.parts.length) (t : ℕ) (h : t + 1 < μ.parts.get i),
      T.absv ⟨i, ⟨t, by beta_reduce; omega⟩⟩ = T.absv ⟨i, ⟨t + 1, h⟩⟩ →
        T.pr ⟨i, ⟨t + 1, h⟩⟩ = false) ∧
    (∀ (i i' : Fin μ.parts.length) (hi : i.val + 1 = i'.val) (t : ℕ)
      (ht : t + 1 < μ.parts.get i) (ht' : t < μ.parts.get i'),
      T.absv ⟨i', ⟨t, ht'⟩⟩ = T.absv ⟨i, ⟨t + 1, ht⟩⟩ → T.pr ⟨i, ⟨t + 1, ht⟩⟩ = true) := by
  refine ⟨fun i t h heq => ?_, fun i i' hi t ht ht' heq => ?_⟩
  · have := (rowOf T hT i).unprimed_of_eq t h (by simp only [rowOf]; rw [dif_pos (show t < μ.parts.get i by omega), dif_pos h]; exact heq)
    rwa [rowOf_primed T hT i (t + 1) h] at this
  · have hc := hT.col_mono i i' (t + 1) t ht ht' hi (by omega)
    have hk : 1 ≤ T.absv ⟨i, ⟨t + 1, ht⟩⟩ := by simp [Filling.absv]
    cases hq : T.pr ⟨i, ⟨t + 1, ht⟩⟩ with
    | true => rfl
    | false =>
      exfalso
      cases hp : T.pr ⟨i', ⟨t, ht'⟩⟩ with
      | false =>
        exact hT.unprimed_col i i' (t + 1) t ht ht' (by omega) (by omega) hq hp heq.symm
      | true =>
        simp only [Filling.cd, code, hp, hq, heq] at hc
        simp at hc
        omega

/-- **Lemma (lem:diag)(b).** `|T|` strictly increases along diagonals; in (row, content)
  coordinates the diagonal neighbour of `(i, t)` is `(i+1, t)`. -/
theorem lem_diag_b {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) (i i' : Fin μ.parts.length) (hi : i.val + 1 = i'.val) (t : ℕ)
    (ht : t < μ.parts.get i) (ht' : t < μ.parts.get i') :
    T.absv ⟨i, ⟨t, ht⟩⟩ < T.absv ⟨i', ⟨t, ht'⟩⟩ := by
  have hlt : μ.parts.get i' < μ.parts.get i := by
    simpa using SP.getElem_lt (la := μ) (i := i.val) (j := i'.val) (by omega) (by exact i'.isLt)
  have ht1 : t + 1 < μ.parts.get i := by omega
  have h1 := absv_le_of_cd_le T _ _ (hT.row_mono i t ht1)
  have h2 := absv_le_of_cd_le T _ _ (hT.col_mono i i' (t + 1) t ht1 ht' hi (by omega))
  rcases Nat.lt_or_ge (T.absv ⟨i, ⟨t, ht⟩⟩) (T.absv ⟨i', ⟨t, ht'⟩⟩) with h | h
  · exact h
  · exfalso
    have e1 : T.absv ⟨i, ⟨t, ht⟩⟩ = T.absv ⟨i, ⟨t + 1, ht1⟩⟩ := by omega
    have e2 : T.absv ⟨i', ⟨t, ht'⟩⟩ = T.absv ⟨i, ⟨t + 1, ht1⟩⟩ := by omega
    have a := (lem_diag_a μ T hT).1 i t ht1 e1
    have b := (lem_diag_a μ T hT).2 i i' hi t ht1 ht' e2
    rw [a] at b
    exact Bool.noConfusion b

end ShiftedOOF
