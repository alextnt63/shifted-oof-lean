import ShiftedOOF.Excited
import ShiftedOOF.Insertion

set_option linter.style.header false

/-!
# §7 (continued). The injection `Φ`, the cases of equality, the complement, shifted evacuation

Tableaux built by the algorithms of `Insertion.lean` are lists of rows; `toFilling` turns such
a tableau into a `Filling`, so that membership in `MST_P` and `SOOT` is the one used everywhere
else.
-/

namespace ShiftedOOF

open Finset

/-! ## Bridges between list tableaux and fillings -/

/-- A list tableau as a filling of the shape `l` (entries `1..n`; `k - 1` is taken mod `n`, which
  is the identity on valid entries). -/
def toFilling (n : ℕ) (hn : 0 < n) (l : List ℕ) (P : STab) :
    Filling n l.length (fun i => l.get i) :=
  fun u =>
    let e := (P.getD u.1 []).getD u.2.val (1, false)
    (⟨(e.1 - 1) % n, Nat.mod_lt _ hn⟩, e.2)

/-- A filling as a list tableau. -/
def ofFilling {n : ℕ} (l : List ℕ) (T : Filling n l.length (fun i => l.get i)) : STab :=
  List.ofFn fun i : Fin l.length => List.ofFn fun t : Fin (l.get i) =>
    (T.absv ⟨i, t⟩, T.pr ⟨i, t⟩)

/-- `T` (a list tableau) lies in `MST_P(l, n)`. -/
def InMSTP (n : ℕ) (l : List ℕ) (T : STab) : Prop :=
  ∃ hn : 0 < n, shapeOf T = l ∧ (∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) ∧
    toFilling n hn l T ∈ SP.MSTPL n l

/-- `T` (a list tableau) lies in `SOOT(λ/l)`. For `λ = ∅` the filling condition is vacuous, so
  the empty tableau is the unique element of `SOOT(∅/∅)`, as in the paper. -/
def InSOOT (la : SP) (l : List ℕ) (T : STab) : Prop :=
  shapeOf T = l ∧ (∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ la.len) ∧
    ∀ hn : 0 < la.len, toFilling la.len hn l T ∈ SP.SOOTL la l

/-- Sanity check: the empty tableau lies in `SOOT(∅/∅)`. -/
theorem inSOOT_empty : InSOOT SP.empty [] [] := by
  refine ⟨rfl, by simp, fun hn => ?_⟩
  simp [SP.empty, SP.len] at hn

/-- All entries are unprimed. -/
def Unprimed (T : STab) : Prop := ∀ row ∈ T, ∀ e ∈ row, e.2 = false

/-- An unprimed shifted tableau of shape `l` with entries in `[n]`: rows weakly increase,
  columns strictly increase (the cell below `(i, t)` is `(i+1, t-1)`). -/
def IsUnprimedTab (n : ℕ) (l : List ℕ) (S : OTab) : Prop :=
  shapeOf S = l ∧ (∀ row ∈ S, ∀ x ∈ row, 1 ≤ x ∧ x ≤ n) ∧
  (∀ i t, t + 1 < (S.getD i []).length → (S.getD i []).getD t 0 ≤ (S.getD i []).getD (t + 1) 0) ∧
  (∀ i t, t + 1 < (S.getD i []).length → t < (S.getD (i + 1) []).length →
    (S.getD i []).getD (t + 1) 0 < (S.getD (i + 1) []).getD t 0)

/-- Unprimed list tableau → marked list tableau. -/
def unprimedSTab (S : OTab) : STab := S.map fun row => row.map fun x => (x, false)

/-- Marked list tableau → its rows of absolute values. -/
def absRows (T : STab) : OTab := T.map fun row => row.map (·.1)

/-- Number of entries with absolute value `k`. -/
def wtL (T : OTab) (k : ℕ) : ℕ := (T.map fun row => row.count k).sum

/-! ## The set `𝒮(λ/μ)` and the map `Φ` -/

/-- The unprimed tableau `S = i + F` of an excited-diagram array (rows `1`-based in values). -/
def arrayRows {la μ : SP} (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :
    OTab :=
  List.ofFn fun i : Fin μ.parts.length => List.ofFn fun t : Fin (μ.parts.get i) =>
    i.val + 1 + (F ⟨i, t⟩).val

/-- `Φ` on unprimed tableaux: `Φ(S) = P_mix(w̄(S))`. -/
def PhiRows (n : ℕ) (S : OTab) : STab := Pmix (revComp n (readingWord S))

/-- `Φ` on excited-diagram arrays. -/
def Phi {la μ : SP} (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) : STab :=
  PhiRows la.len (arrayRows F)

/-- The ground state `S_0(i, j) = i`. -/
def groundRows (μ : List ℕ) : OTab :=
  (List.range μ.length).map fun i => List.replicate (μ.getD i 0) (i + 1)

/-! ## Helper lemmas for the elementary §7 lemmas (`lem_inC1`, `lem_eqlen`, `lem_rowsforced`,
  `prop_soot1`) -/

namespace PhiElem

/-! ### Generic list facts -/

theorem count_ofFn {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    (List.ofFn f).count a = ∑ t, if f t = a then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun t => f t.succ), Fin.sum_univ_succ]
    by_cases h : f 0 = a <;> simp [h, add_comm]

theorem part_eq_get (μ : SP) (i : Fin μ.parts.length) : μ.part i.val = μ.parts.get i := by
  simp [SP.part, List.getD_eq_getElem?_getD]

theorem part_eq_get' (μ : SP) (i : ℕ) (h : i < μ.parts.length) :
    μ.part i = μ.parts.get ⟨i, h⟩ := part_eq_get μ ⟨i, h⟩

theorem part_pos (μ : SP) {i : ℕ} (hi : i < μ.parts.length) : 0 < μ.part i := by
  rw [part_eq_get' μ (i) hi]; exact μ.pos _ (List.get_mem _ _)

theorem lt_len_of_lt_part (μ : SP) {i t : ℕ} (h : t < μ.part i) : i < μ.parts.length := by
  by_contra hc
  simp [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : μ.parts.length ≤ i)] at h

/-- `μ_k ≥ μ_i + (i - k)`. -/
theorem part_gap (μ : SP) {k i : ℕ} (hki : k ≤ i) (hi : i < μ.parts.length) :
    μ.part i + (i - k) ≤ μ.part k := strict_gap μ.parts μ.strict hki hi

/-! ### Arrays -/

variable {la μ : SP}

theorem arrayRows_row (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (i : ℕ)
    (hi : i < μ.parts.length) :
    (arrayRows F).getD i [] =
      List.ofFn fun t : Fin (μ.parts.get ⟨i, hi⟩) => i + 1 + (F ⟨⟨i, hi⟩, t⟩).val := by
  simp [arrayRows, List.getD_eq_getElem?_getD, hi]

theorem arrayRows_row_none (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (i : ℕ)
    (hi : μ.parts.length ≤ i) : (arrayRows F).getD i [] = [] := by
  simp [arrayRows, List.getD_eq_getElem?_getD, hi]

theorem arrayRows_getD (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (i t : ℕ)
    (hi : i < μ.parts.length) (ht : t < μ.parts.get ⟨i, hi⟩) :
    ((arrayRows F).getD i []).getD t 0 = i + 1 + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val := by
  rw [arrayRows_row F i hi]
  have ht2 : t < μ.parts[i] := ht
  simp [List.getD_eq_getElem?_getD, ht2]

theorem wtL_arrayRows (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (k : ℕ) :
    wtL (arrayRows F) k = ∑ r : Fin μ.parts.length,
      (List.ofFn fun t : Fin (μ.parts.get r) => r.val + 1 + (F ⟨r, t⟩).val).count k := by
  simp [wtL, arrayRows, List.map_ofFn, List.sum_ofFn]

theorem wtL_arrayRows_card (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (k : ℕ) : wtL (arrayRows F) k = (univ.filter fun u : Cell μ.parts.length
      (fun i => μ.parts.get i) => u.1.val + 1 + (F u).val = k).card := by
  rw [wtL_arrayRows, card_filter, Fintype.sum_sigma]
  simp only [count_ofFn]

/-- Rows weakly increase, iterated. -/
theorem row_chain {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) (i : Fin μ.parts.length) :
    ∀ d t (ht : t < μ.parts.get i) (ht' : t + d < μ.parts.get i),
      (F ⟨i, ⟨t, ht⟩⟩).val ≤ (F ⟨i, ⟨t + d, ht'⟩⟩).val := by
  intro d
  induction d with
  | zero => intro t ht ht'; exact le_refl _
  | succ d ih =>
    intro t ht ht'
    have h1 := ih t ht (by omega)
    have h2 := hF.row_mono i (t + d) (by omega)
    rw [Fin.le_iff_val_le_val] at h2
    exact le_trans h1 h2

/-- Columns weakly increase going down, iterated: from `(i, t)` to `(i + d, t - d)`. -/
theorem col_chain {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) :
    ∀ d (i i' : Fin μ.parts.length) t t' (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i'),
      i.val + d = i'.val → i.val + t = i'.val + t' →
      (F ⟨i, ⟨t, ht⟩⟩).val ≤ (F ⟨i', ⟨t', ht'⟩⟩).val := by
  intro d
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
    have hi1 : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
    have hg := part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
    rw [part_eq_get μ i'] at hg
    have hmid : t - 1 < μ.parts.get ⟨i.val + 1, hi1⟩ := by
      rw [← part_eq_get' μ (i.val + 1) hi1]; omega
    have c1 := hF.col_mono i ⟨i.val + 1, hi1⟩ t (t - 1) ht hmid rfl (by simp; omega)
    rw [Fin.le_iff_val_le_val] at c1
    have c2 := ih ⟨i.val + 1, hi1⟩ i' (t - 1) t' hmid ht' (by simp; omega) (by simp; omega)
    exact le_trans c1 c2

theorem fits_val {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    u.1.val + (F u).val < la.len ∧ u.2.val < la.part (u.1.val + (F u).val) := hF.fits u

end PhiElem

namespace PhiElem

variable {la μ : SP}

theorem F_zero {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) (hlen : μ.len = la.len) (i : Fin μ.parts.length) (t : ℕ)
    (ht : t < μ.parts.get i) (h : i.val + t + 1 ≤ la.len) : (F ⟨i, ⟨t, ht⟩⟩).val = 0 := by
  have hl : μ.parts.length = la.len := hlen
  have hn1 : la.len - 1 < μ.parts.length := by have := i.isLt; omega
  have hg := part_gap μ (k := i.val) (i := la.len - 1) (by omega) hn1
  have hp := part_pos μ hn1
  rw [part_eq_get μ i] at hg
  have hc : t + (la.len - 1 - i.val - t) < μ.parts.get i := by omega
  have h1 := row_chain hF i (la.len - 1 - i.val - t) t ht hc
  have h0 : 0 < μ.parts.get ⟨la.len - 1, hn1⟩ := by rw [← part_eq_get' μ _ hn1]; exact hp
  have h2 := col_chain hF (la.len - 1 - i.val) i ⟨la.len - 1, hn1⟩ _ 0 hc h0
    (by simp; omega) (by simp; omega)
  have h3 := (hF.fits ⟨⟨la.len - 1, hn1⟩, ⟨0, h0⟩⟩).1
  simp only at h3
  omega

theorem eqlen_a {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) (hlen : μ.len = la.len) (i t : ℕ) (ht : t < μ.part i)
    (h : i + t + 1 ≤ la.len) : ((arrayRows F).getD i []).getD t 0 = i + 1 := by
  have hil := lt_len_of_lt_part μ ht
  have ht' : t < μ.parts.get ⟨i, hil⟩ := by rw [← part_eq_get]; exact ht
  rw [arrayRows_getD F i t hil ht', F_zero hF hlen ⟨i, hil⟩ t ht' h]

end PhiElem

namespace PhiElem

/-! ### `f_c` for a strict partition -/

theorem lt_f_iff (μ : SP) (i t : ℕ) : i < μ.f t ↔ i < μ.parts.length ∧ t < μ.part i := by
  constructor
  · intro h
    have hle := SP.f_le μ t
    unfold SP.len at hle
    have := (lt_part_iff_le_f μ t (i + 1) (by omega) (by unfold SP.len; omega)).mpr (by omega)
    simpa using And.intro (show i < μ.parts.length by omega) this
  · rintro ⟨hi, ht⟩
    have := (lt_part_iff_le_f μ t (i + 1) (by omega) (by unfold SP.len; omega)).mp (by simpa using ht)
    omega

theorem f_succ_le (μ : SP) (s : ℕ) : μ.f s ≤ μ.f (s + 1) + 1 := by
  by_contra hc
  push Not at hc
  have h1 := (lt_f_iff μ (μ.f s - 1) s).mp (by omega)
  have h2 := SP.part_lt μ (i := μ.f s - 2) (j := μ.f s - 1) (by omega) h1.1
  have h3 := (lt_f_iff μ (μ.f s - 2) (s + 1)).mpr ⟨by omega, by omega⟩
  omega

theorem f_add_le (μ : SP) (a : ℕ) : ∀ d, μ.f a ≤ μ.f (a + d) + d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have := f_succ_le μ (a + d)
    rw [show a + (d + 1) = a + d + 1 by omega]; omega

/-- The unique element of `SOOT(λ/μ)` when `ℓ(μ) = ℓ(λ)` and `λ_i = μ_i` for `i ≥ 2`. -/
def sootOne (la μ : SP) (hlen : μ.len = la.len) :
    Filling la.len μ.parts.length (fun i => μ.parts.get i) := fun u =>
  (⟨la.len - μ.f u.2.val + u.1.val, by
      have h1 := (lt_f_iff μ u.1.val u.2.val).mpr ⟨u.1.isLt, by rw [part_eq_get μ u.1]; exact u.2.isLt⟩
      have h2 := SP.f_le μ u.2.val
      omega⟩,
    decide (0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1)))

theorem sootOne_absv (la μ : SP) (hlen : μ.len = la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (sootOne la μ hlen).absv u = la.len - μ.f u.2.val + u.1.val + 1 := rfl

theorem sootOne_pr (la μ : SP) (hlen : μ.len = la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (sootOne la μ hlen).pr u = decide (0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1)) := rfl

theorem cell_lt_f (μ : SP) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    u.1.val < μ.f u.2.val :=
  (lt_f_iff μ u.1.val u.2.val).mpr ⟨u.1.isLt, by rw [part_eq_get μ u.1]; exact u.2.isLt⟩

theorem sootOne_mstp (la μ : SP) (hlen : μ.len = la.len) : IsMSTP (sootOne la μ hlen) := by
  have hfl : ∀ c, μ.f c ≤ la.len := fun c => hlen ▸ SP.f_le μ c
  constructor
  · intro i t h
    have a1 := μ.f_anti (show t ≤ t + 1 by omega)
    have a2 := f_succ_le μ t
    have a3 := hfl t
    have h' : t + 1 < μ.parts.get i := h
    have ht0 : t < μ.parts.get i := by omega
    have a4 := cell_lt_f μ ⟨i, ⟨t, ht0⟩⟩
    simp only at a4
    simp only [Filling.cd, sootOne_absv]
    have q1 := sootOne_pr la μ hlen ⟨i, ⟨t, ht0⟩⟩
    have q2 := sootOne_pr la μ hlen ⟨i, ⟨t + 1, h⟩⟩
    revert q1 q2
    cases (sootOne la μ hlen).pr ⟨i, ⟨t, ht0⟩⟩ <;> cases (sootOne la μ hlen).pr ⟨i, ⟨t + 1, h⟩⟩ <;>
      intro q1 q2 <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;>
      simp at q1 q2 <;> omega
  · intro i i' t t' ht ht' h1 h2
    have ht0 : t = t' + 1 := by omega
    subst ht0
    have a1 := μ.f_anti (show t' ≤ t' + 1 by omega)
    have a2 := f_succ_le μ t'
    have a3 := hfl t'
    have a4 := cell_lt_f μ ⟨i, ⟨t' + 1, ht⟩⟩
    simp only at a4
    simp only [Filling.cd, sootOne_absv]
    have q1 := sootOne_pr la μ hlen ⟨i, ⟨t' + 1, ht⟩⟩
    have q2 := sootOne_pr la μ hlen ⟨i', ⟨t', ht'⟩⟩
    revert q1 q2
    cases (sootOne la μ hlen).pr ⟨i, ⟨t' + 1, ht⟩⟩ <;> cases (sootOne la μ hlen).pr ⟨i', ⟨t', ht'⟩⟩ <;>
      intro q1 q2 <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;>
      simp at q1 q2 <;> omega
  · intro i t t' ht ht' htt hp hp' habs
    simp only [sootOne_pr, decide_eq_true_eq] at hp hp'
    simp only [sootOne_absv] at habs
    have a1 := μ.f_anti (show t ≤ t' - 1 by omega)
    have a3 := hfl t
    have a4 := hfl t'
    have a5 := cell_lt_f μ ⟨i, ⟨t, ht⟩⟩
    have a6 := cell_lt_f μ ⟨i, ⟨t', ht'⟩⟩
    simp only at a5 a6
    omega
  · intro i i' t t' ht ht' hii h2 hp hp' habs
    simp only [sootOne_pr, decide_eq_false_iff_not, not_and, not_lt] at hp hp'
    simp only [sootOne_absv] at habs
    rw [Fin.lt_def] at hii
    have hpt := hp (by omega)
    have a1 := f_add_le μ t' (t - 1 - t')
    rw [show t' + (t - 1 - t') = t - 1 by omega] at a1
    have a2 := μ.f_anti (show t - 1 ≤ t by omega)
    have a3 := hfl t
    have a4 := hfl t'
    have a5 := cell_lt_f μ ⟨i, ⟨t, ht⟩⟩
    have a6 := cell_lt_f μ ⟨i', ⟨t', ht'⟩⟩
    simp only at a5 a6
    omega
  · intro i h
    simp [sootOne_pr]

/-- `|T|` strictly increases down a diagonal, iterated. -/
theorem diag_chain {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) : ∀ d (i i' : Fin μ.parts.length) (t : ℕ) (ht : t < μ.parts.get i)
      (ht' : t < μ.parts.get i'), i.val + d = i'.val →
      T.absv ⟨i, ⟨t, ht⟩⟩ + d ≤ T.absv ⟨i', ⟨t, ht'⟩⟩ := by
  intro d
  induction d with
  | zero =>
    intro i i' t ht ht' h
    have : i = i' := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    intro i i' t ht ht' h
    have hm : i.val + d < μ.parts.length := by have := i'.isLt; omega
    have hlt := SP.part_lt μ (i := i.val + d) (j := i'.val) (by omega) i'.isLt
    rw [part_eq_get μ i', part_eq_get' μ (i.val + d) hm] at hlt
    have htm : t < μ.parts.get ⟨i.val + d, hm⟩ := by omega
    have h1 := ih i ⟨i.val + d, hm⟩ t ht htm rfl
    have h2 := lem_diag_b μ T hT ⟨i.val + d, hm⟩ i' (by simp; omega) t htm ht'
    omega

theorem f_eq_of (la μ : SP) (h : μ.Subset la) (hlen : μ.len = la.len)
    (heq : ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) (j : ℕ) (hj : j < μ.part 0) :
    la.f j = μ.f j := by
  unfold SP.f
  rw [← hlen]
  congr 1
  apply filter_congr
  intro k hk
  simp only [mem_range] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨fun _ => hj, fun _ => lt_of_lt_of_le hj (h.2 0)⟩
  · rw [heq k hk0 (by omega)]

theorem soot1_uniq (la μ : SP) (h : μ.Subset la) (hlen : μ.len = la.len)
    (heq : ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i)
    (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hT : T ∈ SP.SOOTL la μ.parts) :
    T = sootOne la μ hlen := by
  have hM : IsMSTP T := by
    have := Finset.mem_of_mem_filter _ hT
    simpa [MSTP] using this
  have hfl : ∀ c, μ.f c ≤ la.len := fun c => hlen ▸ SP.f_le μ c
  have hval : ∀ (u : Cell μ.parts.length (fun i => μ.parts.get i)),
      T.absv u = la.len - μ.f u.2.val + u.1.val + 1 := by
    intro u
    obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := u
    simp only
    have hl0 : 0 < μ.parts.length := by omega
    have flag := ((lem_firstrow la μ.parts hl0 μ.strict T).mp hT).2
    have hk := cell_lt_f μ ⟨⟨i, hi⟩, ⟨t, ht⟩⟩
    simp only at hk
    have hk1 := (lt_f_iff μ (μ.f t - 1) t).mp (by omega)
    have h0 := (lt_f_iff μ 0 t).mp (by omega)
    have ht0 : t < μ.parts.get ⟨0, hl0⟩ := by rw [← part_eq_get]; exact h0.2
    have htk : t < μ.parts.get ⟨μ.f t - 1, hk1.1⟩ := by rw [← part_eq_get]; exact hk1.2
    have fl := flag t ht0
    rw [f_eq_of la μ h hlen heq t h0.2] at fl
    have c1 := diag_chain μ T hM i ⟨0, hl0⟩ ⟨i, hi⟩ t ht0 ht (by simp)
    have c2 := diag_chain μ T hM (μ.f t - 1 - i) ⟨i, hi⟩ ⟨μ.f t - 1, hk1.1⟩ t ht htk
      (by simp; omega)
    have top := (T ⟨⟨μ.f t - 1, hk1.1⟩, ⟨t, htk⟩⟩).1.isLt
    simp only [Filling.absv] at c1 c2 fl ⊢
    omega
  funext u
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := u
  have hv := hval ⟨⟨i, hi⟩, ⟨t, ht⟩⟩
  simp only at hv
  have hpr : T.pr ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ = (sootOne la μ hlen).pr ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := by
    rw [sootOne_pr]
    simp only
    cases t with
    | zero => simpa using hM.diag ⟨i, hi⟩ ht
    | succ s =>
      by_cases hc : μ.f (s + 1) < μ.f s
      · have hs := f_succ_le μ s
        have hk := cell_lt_f μ ⟨⟨i, hi⟩, ⟨s + 1, ht⟩⟩
        simp only at hk
        have hi1 := (lt_f_iff μ (i + 1) s).mp (by omega)
        have hs' : s < μ.parts.get ⟨i + 1, hi1.1⟩ := by rw [← part_eq_get]; exact hi1.2
        have e := hval ⟨⟨i + 1, hi1.1⟩, ⟨s, hs'⟩⟩
        simp only at e
        have hv' := hv
        have e1 : T.absv ⟨⟨i + 1, hi1.1⟩, ⟨s, hs'⟩⟩ = T.absv ⟨⟨i, hi⟩, ⟨s + 1, ht⟩⟩ := by
          have := hfl s; have := hfl (s + 1); rw [e, hv']; omega
        have := (lem_diag_a μ T hM).2 ⟨i, hi⟩ ⟨i + 1, hi1.1⟩ rfl s ht hs' e1
        rw [this]
        simp [hc]
      · have hs := μ.f_anti (show s ≤ s + 1 by omega)
        have ht2 : s + 1 < μ.parts.get ⟨i, hi⟩ := ht
        have hs0 : s < μ.parts.get ⟨i, hi⟩ := by omega
        have e := hval ⟨⟨i, hi⟩, ⟨s, hs0⟩⟩
        simp only at e
        have hv' := hv
        have e1 : T.absv ⟨⟨i, hi⟩, ⟨s, hs0⟩⟩ = T.absv ⟨⟨i, hi⟩, ⟨s + 1, ht⟩⟩ := by
          have := hfl s; have := hfl (s + 1); rw [e, hv']; omega
        have := (lem_diag_a μ T hM).1 ⟨i, hi⟩ s ht e1
        rw [this]
        simp [hc]
  apply Prod.ext
  · apply Fin.ext
    have : (T ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).1.val + 1 = la.len - μ.f t + i + 1 := hv
    show (T ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).1.val = la.len - μ.f t + i
    omega
  · exact hpr

end PhiElem

namespace PhiElem

/-! ### Standardization and the word `w̄(S)` -/

theorem filter_range_length (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range m).filter (fun j => decide (p j))).length = ((Finset.range m).filter p).card := by
  rw [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

theorem st_getD (w : List ℕ) (k : ℕ) (hk : k < w.length) :
    (standardize w).getD k 0 = 1 + ((Finset.range w.length).filter fun j =>
      w.getD j 0 < w.getD k 0 ∨ (w.getD j 0 = w.getD k 0 ∧ j < k)).card := by
  rw [← filter_range_length]
  simp [standardize, List.getD_eq_getElem?_getD, hk]

theorem st_lt (w : List ℕ) (a b : ℕ) (ha : a < w.length) (hb : b < w.length)
    (h : w.getD a 0 < w.getD b 0 ∨ (w.getD a 0 = w.getD b 0 ∧ a < b)) :
    (standardize w).getD a 0 < (standardize w).getD b 0 := by
  rw [st_getD w a ha, st_getD w b hb]
  have hss : ((Finset.range w.length).filter fun j =>
      w.getD j 0 < w.getD a 0 ∨ (w.getD j 0 = w.getD a 0 ∧ j < a)) ⊂
      ((Finset.range w.length).filter fun j =>
      w.getD j 0 < w.getD b 0 ∨ (w.getD j 0 = w.getD b 0 ∧ j < b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simp only [mem_filter, mem_range]; omega
      · simp only [mem_filter, mem_range]; omega
    · intro j
      simp only [mem_filter, mem_range]
      omega
  have := Finset.card_lt_card hss
  omega

theorem revComp_eq (n : ℕ) (S : OTab) :
    revComp n (readingWord S) = (S.map fun row => (row.map fun x => n + 1 - x).reverse).flatten := by
  simp [revComp, readingWord, List.map_flatten, List.reverse_flatten, List.map_reverse,
    Function.comp_def]

theorem getD_flatten (L : List (List ℕ)) : ∀ i s, i < L.length → s < (L.getD i []).length →
    L.flatten.getD (((L.map List.length).take i).sum + s) 0 = (L.getD i []).getD s 0 := by
  induction L with
  | nil => intro i s h; simp at h
  | cons r rs ih =>
    intro i s hi hs
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hs
      simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, zero_add,
        List.getD_cons_zero]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]
    | succ k =>
      simp only [List.getD_cons_succ, List.length_cons] at hs hi ⊢
      have := ih k s (by omega) hs
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      rw [List.getD_eq_getElem?_getD] at this
      rw [← this]
      congr 2
      omega

theorem getD_mem {α : Type*} (l : List α) (d : α) (t : ℕ) (h : t < l.length) : l.getD t d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem rev_map_getD (l : List ℕ) (f : ℕ → ℕ) (s : ℕ) (hs : s < l.length) :
    ((l.map f).reverse).getD s 0 = f (l.getD (l.length - 1 - s) 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getD_eq_getElem _ _ (by omega)]
  simp [List.getElem_reverse]

theorem letter (n : ℕ) (μ : SP) (S : OTab) (hshape : shapeOf S = μ.parts) (i s : ℕ)
    (hi : i < μ.parts.length) (hs : s < μ.part i) :
    (revComp n (readingWord S)).getD (partialSum μ.parts i + s) 0 =
      n + 1 - (S.getD i []).getD (μ.part i - 1 - s) 0 := by
  have hSlen : S.length = μ.parts.length := by rw [← hshape]; simp [shapeOf]
  have hrow : (S.getD i []).length = μ.part i := by
    rw [SP.part, ← hshape]
    simp [shapeOf, List.getD_eq_getElem?_getD, show i < S.length by omega]
  have hmapL : (S.map fun row => (row.map fun x => n + 1 - x).reverse).map List.length =
      μ.parts := by
    rw [← hshape]; simp [shapeOf, Function.comp_def]
  have hLi : (S.map fun row => (row.map fun x => n + 1 - x).reverse).getD i [] =
      ((S.getD i []).map fun x => n + 1 - x).reverse := by
    simp [List.getD_eq_getElem?_getD, show i < S.length by omega]
  rw [revComp_eq]
  unfold partialSum
  rw [← hmapL, getD_flatten _ i s (by simp; omega)
    (by rw [hLi]; simp only [List.length_reverse, List.length_map, hrow]; omega), hLi]
  rw [rev_map_getD _ _ s (by omega), hrow]

end PhiElem

open PhiElem

/-! ## Theorem 23 and its lemmas -/

/-- **Lemma (lem:inC1).** -/
theorem lem_inC1 (n : ℕ) (μ : SP) (S : OTab) (hS : IsUnprimedTab n μ.parts S) :
    IsC1 μ.parts (standardize (revComp n (readingWord S))) := by
  obtain ⟨hshape, hent, hrow, hcol⟩ := hS
  have hSlen : S.length = μ.parts.length := by rw [← hshape]; simp [shapeOf]
  have hrowlen : ∀ i, (S.getD i []).length = μ.part i := by
    intro i
    rw [SP.part, ← hshape]
    rcases Nat.lt_or_ge i S.length with h | h
    · simp [shapeOf, List.getD_eq_getElem?_getD, h]
    · simp [shapeOf, List.getD_eq_getElem?_getD, h]
  have hwlen : (revComp n (readingWord S)).length = μ.parts.sum := by
    rw [revComp_eq, List.length_flatten, ← hshape]
    simp [shapeOf, Function.comp_def]
  have hpos : ∀ i s, i < μ.parts.length → s < μ.part i →
      partialSum μ.parts i + s < (revComp n (readingWord S)).length := by
    intro i s hi hs
    rw [hwlen, partialSum, ← List.sum_take_add_sum_drop μ.parts (i + 1),
      List.sum_take_succ _ _ hi]
    have : μ.parts[i] = μ.part i := by simp [SP.part, List.getD_eq_getElem?_getD, hi]
    omega
  have hent' : ∀ i t, i < μ.parts.length → t < μ.part i → (S.getD i []).getD t 0 ≤ n := by
    intro i t hi ht
    exact (hent _ (getD_mem S [] i (by omega)) _ (getD_mem _ 0 t (by rw [hrowlen]; exact ht))).2
  refine ⟨by simp [standardize, hwlen], ?_, ?_⟩
  · intro i hi t ht
    change t + 1 < μ.part i at ht
    rw [show partialSum μ.parts i + t + 1 = partialSum μ.parts i + (t + 1) by ring]
    apply st_lt _ _ _ (hpos i t hi (by omega)) (hpos i (t + 1) hi ht)
    rw [letter n μ S hshape i t hi (by omega), letter n μ S hshape i (t + 1) hi ht]
    have := hrow i (μ.part i - 1 - (t + 1)) (by rw [hrowlen]; omega)
    rw [show μ.part i - 1 - (t + 1) + 1 = μ.part i - 1 - t by omega] at this
    omega
  · intro i hi1 t ht1 ht2
    change t ≤ μ.part (i + 1) at ht2
    change (standardize (revComp n (readingWord S))).getD (partialSum μ.parts (i + 1) + t - 1) 0 <
      (standardize (revComp n (readingWord S))).getD
        (partialSum μ.parts i + t + μ.part i - μ.part (i + 1) - 1) 0
    have hlt := SP.part_lt μ (i := i) (j := i + 1) (by omega) hi1
    rw [show partialSum μ.parts (i + 1) + t - 1 = partialSum μ.parts (i + 1) + (t - 1) by omega,
      show partialSum μ.parts i + t + μ.part i - μ.part (i + 1) - 1 =
        partialSum μ.parts i + (t + μ.part i - μ.part (i + 1) - 1) by omega]
    apply st_lt _ _ _ (hpos (i + 1) (t - 1) hi1 (by omega)) (hpos i _ (by omega) (by omega))
    left
    rw [letter n μ S hshape (i + 1) (t - 1) hi1 (by omega),
      letter n μ S hshape i (t + μ.part i - μ.part (i + 1) - 1) (by omega) (by omega)]
    rw [show μ.part (i + 1) - 1 - (t - 1) = μ.part (i + 1) - t by omega,
      show μ.part i - 1 - (t + μ.part i - μ.part (i + 1) - 1) = μ.part (i + 1) - t by omega]
    have r1 := hrow i (μ.part (i + 1) - t) (by rw [hrowlen]; omega)
    have c1 := hcol i (μ.part (i + 1) - t) (by rw [hrowlen]; omega) (by rw [hrowlen]; omega)
    have e := hent' (i + 1) (μ.part (i + 1) - t) hi1 (by omega)
    omega

/-! ### Helpers for `lem_trunc`: mixed insertion, one step at a time -/

/-- Outcome of one step of `mixedInsertAux`. -/
inductive StepR_eb
  | done (P : STab) (r : ℕ)
  | cont (P : STab) (v : ML) (m : Mode) (idx : ℕ)

/-- One step of `mixedInsertAux`. -/
def step_eb (P : STab) (val : ML) : Mode → ℕ → StepR_eb
  | .row, i =>
    if P.length ≤ i then .done (P ++ [[val]]) i else
    let row := P.getD i []
    match row.findIdx? (fun y => decide (val.1 < y.1)) with
    | none => .done (P.set i (row ++ [val])) i
    | some pos =>
      let y := row.getD pos (0, false)
      let P' := P.set i (row.set pos val)
      if !y.2 && pos == 0 then .cont P' (y.1, true) .col (i + 1)
      else if !y.2 then .cont P' y .row (i + 1)
      else .cont P' y .col (i + pos + 1)
  | .col, c =>
    let rs := colRows P c
    match (rs.filter fun r => decide (val.1 < (getE P r c).1)).head? with
    | none =>
      let rNew := match rs.getLast? with
        | some r => r + 1
        | none => 0
      .done (appendAt P rNew val) rNew
    | some r =>
      let z := getE P r c
      let P' := P.set r ((P.getD r []).set (c - r) val)
      if z.2 then .cont P' z .col (c + 1)
      else .cont P' z .row (r + 1)

def runR_eb (f : ℕ) : StepR_eb → STab × ℕ
  | .done P r => (P, r)
  | .cont P v m i => mixedInsertAux f P v m i

theorem mixedInsertAux_succ_eb (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ) :
    mixedInsertAux (f + 1) P val m i = runR_eb f (step_eb P val m i) := by
  cases m with
  | row =>
    simp only [mixedInsertAux, step_eb]
    by_cases h : P.length ≤ i
    · simp [h, runR_eb]
    · rw [if_neg h, if_neg h]
      cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
      | none => rfl
      | some pos => simp only; split_ifs <;> rfl
  | col =>
    simp only [mixedInsertAux, step_eb]
    cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
    | none => rfl
    | some r => simp only; split_ifs <;> rfl

/-! ## Content -/

/-- Absolute values of the entries, row by row. -/
def ents_eb (P : STab) : List ℕ := (P.map fun r => r.map (·.1)).flatten

theorem ents_append_eb (P Q : STab) : ents_eb (P ++ Q) = ents_eb P ++ ents_eb Q := by
  simp [ents_eb]

theorem ents_set_eb (P : STab) (i : ℕ) (r : List ML) (hi : i < P.length) :
    (ents_eb (P.set i r) ++ (P.getD i []).map (·.1)).Perm (ents_eb P ++ r.map (·.1)) := by
  have e1 : P = P.take i ++ (P.getD i []) :: P.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi]; simp
  have e2 : P.set i r = P.take i ++ r :: P.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_cond_eq_true _ _ (eq_true hi)]
  rw [e2]
  conv_rhs => rw [e1]
  rw [List.perm_iff_count]; intro a
  simp only [ents_eb, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.count_append]
  omega

theorem row_set_perm_eb (row : List ML) (pos : ℕ) (v : ML) (hp : pos < row.length) :
    ((row.set pos v).map (·.1) ++ [(row.getD pos (0, false)).1]).Perm
      (row.map (·.1) ++ [v.1]) := by
  have e1 : row = row.take pos ++ (row.getD pos (0, false)) :: row.drop (pos + 1) := by
    rw [List.getD_eq_getElem _ _ hp]; simp
  have e2 : row.set pos v = row.take pos ++ v :: row.drop (pos + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_cond_eq_true _ _ (eq_true hp)]
  rw [e2]
  conv_rhs => rw [e1]
  rw [List.perm_iff_count]; intro a
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, List.map_nil,
    List.count_nil]
  omega


theorem findIdx_some_eb {row : List ML} {p : ML → Bool} {pos : ℕ}
    (h : row.findIdx? p = some pos) :
    pos < row.length ∧ p (row.getD pos (0, false)) = true ∧
      ∀ j < pos, p (row.getD j (0, false)) = false := by
  obtain ⟨hl, hp, hj⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨hl, by rw [List.getD_eq_getElem _ _ hl]; exact hp, fun j hjp => ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using hj j hjp

theorem findIdx_none_eb {row : List ML} {p : ML → Bool} (h : row.findIdx? p = none) :
    ∀ x ∈ row, p x = false := List.findIdx?_eq_none_iff.mp h

theorem getD_mem_eb {α : Type*} (l : List α) (d : α) (t : ℕ) (h : t < l.length) :
    l.getD t d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem mem_ents_eb {P : STab} {i : ℕ} {e : ML} (hi : i < P.length) (he : e ∈ P.getD i []) :
    e.1 ∈ ents_eb P := by
  simp only [ents_eb, List.mem_flatten, List.mem_map]
  exact ⟨_, ⟨P.getD i [], getD_mem_eb _ _ _ hi, rfl⟩, List.mem_map_of_mem (f := fun x : ML => x.1) he⟩

theorem ents_appendAt_eb (P : STab) (r : ℕ) (v : ML) :
    (ents_eb (appendAt P r v)).Perm (ents_eb P ++ [v.1]) := by
  unfold appendAt
  split_ifs with h
  · have := ents_set_eb P r (P.getD r [] ++ [v]) h
    rw [List.perm_iff_count] at this ⊢
    intro a; have := this a
    simp only [List.map_append, List.count_append, List.map_cons, List.map_nil] at this ⊢
    omega
  · rw [ents_append_eb]; simp [ents_eb]

theorem mem_colRows_eb {P : STab} {c r : ℕ} (h : r ∈ colRows P c) :
    r < P.length ∧ r ≤ c ∧ c < r + (P.getD r []).length := by
  simp only [colRows, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem head_filter_some_eb {l : List ℕ} {p : ℕ → Bool} {r : ℕ} (h : (l.filter p).head? = some r) :
    r ∈ l ∧ p r = true := by
  have hm : r ∈ l.filter p := List.mem_of_mem_head? h
  simpa using hm

/-- Content bookkeeping for one step. -/
theorem step_content_eb (P : STab) (val : ML) (m : Mode) (i : ℕ) :
    (∀ P' r, step_eb P val m i = .done P' r → (ents_eb P').Perm (ents_eb P ++ [val.1])) ∧
    (∀ P' v m' i', step_eb P val m i = .cont P' v m' i' →
      (ents_eb P' ++ [v.1]).Perm (ents_eb P ++ [val.1]) ∧ val.1 < v.1 ∧ v.1 ∈ ents_eb P) := by
  cases m with
  | row =>
    simp only [step_eb]
    by_cases h : P.length ≤ i
    · simp only [h, if_true]
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd; rw [ents_append_eb]; simp [ents_eb]
    · simp only [h, if_false]
      have hi : i < P.length := by omega
      cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
      | none =>
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
        cases hd
        have := ents_set_eb P i (P.getD i [] ++ [val]) hi
        rw [List.perm_iff_count] at this ⊢
        intro a; have := this a
        simp only [List.map_append, List.count_append, List.map_cons, List.map_nil] at this ⊢
        omega
      | some pos =>
        obtain ⟨hpl, hpv, -⟩ := findIdx_some_eb hf
        simp only [decide_eq_true_eq] at hpv
        have hmem := mem_ents_eb hi (getD_mem_eb _ (0, false) pos hpl)
        have key : (ents_eb (P.set i ((P.getD i []).set pos val)) ++
            [((P.getD i []).getD pos (0, false)).1]).Perm (ents_eb P ++ [val.1]) := by
          have h1 := ents_set_eb P i ((P.getD i []).set pos val) hi
          have h2 := row_set_perm_eb (P.getD i []) pos val hpl
          rw [List.perm_iff_count] at h1 h2 ⊢
          intro a; have h1 := h1 a; have h2 := h2 a
          simp only [List.count_append] at h1 h2 ⊢
          omega
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
        · simp only at hd; split_ifs at hd
        · simp only at hc
          split_ifs at hc <;> cases hc <;> exact ⟨key, hpv, hmem⟩
  | col =>
    simp only [step_eb]
    cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
    | none =>
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd; exact ents_appendAt_eb _ _ _
    | some r =>
      obtain ⟨hr, hz⟩ := head_filter_some_eb hf
      simp only [decide_eq_true_eq] at hz
      obtain ⟨hrl, hrc, hcl⟩ := mem_colRows_eb hr
      have hpl : i - r < (P.getD r []).length := by omega
      have hmem := mem_ents_eb hrl (getD_mem_eb _ (0, false) (i - r) hpl)
      have key : (ents_eb (P.set r ((P.getD r []).set (i - r) val)) ++
          [(getE P r i).1]).Perm (ents_eb P ++ [val.1]) := by
        have h1 := ents_set_eb P r ((P.getD r []).set (i - r) val) hrl
        have h2 := row_set_perm_eb (P.getD r []) (i - r) val hpl
        rw [List.perm_iff_count] at h1 h2 ⊢
        intro a; have h1 := h1 a; have h2 := h2 a
        simp only [List.count_append, getE] at h1 h2 ⊢
        omega
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
      · simp only at hd; split_ifs at hd
      · simp only at hc
        split_ifs at hc <;> cases hc <;> exact ⟨key, hz, hmem⟩

/-- With enough fuel, mixed insertion adds exactly the letter `val` to the content. -/
theorem run_content_eb (B : ℕ) : ∀ (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ),
    (∀ e ∈ ents_eb P, e ≤ B) → val.1 ≤ B → B - val.1 < f →
    (ents_eb (mixedInsertAux f P val m i).1).Perm (ents_eb P ++ [val.1]) := by
  intro f
  induction f with
  | zero => intro P val m i _ _ h; omega
  | succ f ih =>
    intro P val m i hB hv hf
    rw [mixedInsertAux_succ_eb]
    obtain ⟨hd, hc⟩ := step_content_eb P val m i
    cases hs : step_eb P val m i with
    | done P' r => exact hd P' r hs
    | cont P' v m' i' =>
      obtain ⟨hp, hlt, hmem⟩ := hc P' v m' i' hs
      have hvB := hB _ hmem
      have hB' : ∀ e ∈ ents_eb P', e ≤ B := by
        intro e he
        have : e ∈ ents_eb P ++ [val.1] := hp.subset (List.mem_append_left _ he)
        simp only [List.mem_append, List.mem_singleton] at this
        rcases this with h | h
        · exact hB e h
        · omega
      have := ih P' v m' i' hB' hvB (by omega)
      simpa only [runR_eb] using this.trans hp


/-- One insertion of an unprimed letter into row `0`, tableau only. -/
def insF_eb (f : ℕ) (P : STab) (x : ℕ) : STab := (mixedInsertAux f P (x, false) .row 0).1

theorem foldl_fst_eb (f : ℕ) : ∀ (l : List (ℕ × ℕ)) (PQ : STab × OTab),
    (l.foldl (fun (PQ : STab × OTab) (xt : ℕ × ℕ) =>
      let r := mixedInsertAux f PQ.1 (xt.1, false) .row 0
      (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) PQ).1 = (l.map Prod.fst).foldl (insF_eb f) PQ.1 := by
  intro l
  induction l with
  | nil => intro PQ; rfl
  | cons a l ih => intro PQ; simp only [List.foldl_cons, List.map_cons]; rw [ih]; rfl

theorem mixedPQ_fst_eb (w : List ℕ) :
    (mixedPQ w).1 = w.foldl (insF_eb (4 * w.length + 4)) [] := by
  unfold mixedPQ
  rw [foldl_fst_eb, List.zipIdx_map_fst]

theorem fold_content_eb (B f : ℕ) (hf : B < f) : ∀ (l : List ℕ) (P : STab),
    (∀ e ∈ ents_eb P, e ≤ B) → (∀ x ∈ l, x ≤ B) →
    (ents_eb (l.foldl (insF_eb f) P)).Perm (ents_eb P ++ l) := by
  intro l
  induction l with
  | nil => intro P _ _; simp
  | cons x l ih =>
    intro P hP hl
    simp only [List.foldl_cons]
    have h1 := run_content_eb B f P (x, false) .row 0 hP (hl x (by simp)) (by simp; omega)
    have hP' : ∀ e ∈ ents_eb (insF_eb f P x), e ≤ B := by
      intro e he
      have := h1.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hP e h
      · rw [h]; exact hl x (by simp)
    have h2 := ih (insF_eb f P x) hP' (fun y hy => hl y (by simp [hy]))
    refine h2.trans ?_
    have : (ents_eb (insF_eb f P x) ++ l).Perm (ents_eb P ++ [x] ++ l) := h1.append_right l
    simpa using this

theorem standardize_length_eb (w : List ℕ) : (standardize w).length = w.length := by
  simp [standardize]

theorem standardize_le_eb (w : List ℕ) : ∀ x ∈ standardize w, x ≤ w.length + 1 := by
  intro x hx
  simp only [standardize, List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have := List.length_filter_le (fun j => decide (w.getD j 0 < w.getD k 0 ∨
    (w.getD j 0 = w.getD k 0 ∧ j < k))) (List.range w.length)
  simp only [List.length_range] at this
  omega

theorem standardize_nodup_eb (w : List ℕ) : (standardize w).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only at hab
  rw [standardize_length_eb] at ha hb
  have ga : (standardize w)[a]'(by rw [standardize_length_eb]; exact ha) =
      (standardize w).getD a 0 := (List.getD_eq_getElem _ _ _).symm
  have gb : (standardize w)[b]'(by rw [standardize_length_eb]; exact hb) =
      (standardize w).getD b 0 := (List.getD_eq_getElem _ _ _).symm
  rw [ga, gb] at hab
  apply Fin.ext
  simp only
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases Nat.lt_or_ge (w.getD b 0) (w.getD a 0) with h' | h'
    · have := PhiElem.st_lt w b a hb ha (Or.inl h'); omega
    · have := PhiElem.st_lt w a b ha hb (by omega); omega
  · rcases Nat.lt_or_ge (w.getD a 0) (w.getD b 0) with h' | h'
    · have := PhiElem.st_lt w a b ha hb (Or.inl h'); omega
    · have := PhiElem.st_lt w b a hb ha (by omega); omega

theorem map_idxOf_eb (u : List ℕ) :
    (standardize u).map (fun e => u.getD ((standardize u).idxOf e) 0) = u := by
  apply List.ext_getElem (by simp [standardize_length_eb])
  intro j h1 h2
  simp only [List.getElem_map]
  rw [(standardize_nodup_eb u).idxOf_getElem, List.getD_eq_getElem _ _ h2]

theorem ents_Pmix_eb (u : List ℕ) : (ents_eb (Pmix u)).Perm u := by
  have e1 : ents_eb (Pmix u) = (ents_eb (mixedPQ (standardize u)).1).map
      (fun e => u.getD ((standardize u).idxOf e) 0) := by
    simp [ents_eb, Pmix, List.map_flatten, Function.comp_def]
  rw [e1]
  have h := fold_content_eb (u.length + 1) (4 * (standardize u).length + 4)
    (by rw [standardize_length_eb]; omega) (standardize u) [] (by simp [ents_eb])
    (by intro x hx; have := standardize_le_eb u x hx; omega)
  rw [← mixedPQ_fst_eb] at h
  simp only [ents_eb, List.map_nil, List.flatten_nil, List.nil_append] at h
  have := h.map (fun e => u.getD ((standardize u).idxOf e) 0)
  rw [map_idxOf_eb] at this
  exact this

theorem wtL_absRows_eb (T : STab) (x : ℕ) : wtL (absRows T) x = (ents_eb T).count x := by
  simp [wtL, absRows, ents_eb, List.count_flatten, Function.comp_def]

theorem lem_trunc_a_eb (u : List ℕ) (x : ℕ) : wtL (absRows (Pmix u)) x = u.count x := by
  rw [wtL_absRows_eb]; exact (ents_Pmix_eb u).count_eq x


/-! ## Validity of shifted tableaux under mixed insertion -/

theorem getD_set_eb {α : Type*} (l : List α) (i j : ℕ) (a d : α) :
    (l.set i a).getD j d = if i = j ∧ i < l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : l.length ≤ i)]
  · simp [h1]

theorem getD_concat_eb {α : Type*} (l : List α) (j : ℕ) (a d : α) :
    (l ++ [a]).getD j d = if j = l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy j l.length with h | h | h
  · rw [List.getElem?_append_left h]; simp [show j ≠ l.length by omega]
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp [show j ≠ l.length by omega]

def ln_eb (P : STab) (r : ℕ) : ℕ := (P.getD r []).length
def ev_eb (P : STab) (r t : ℕ) : ℕ := ((P.getD r []).getD t (0, false)).1
def In_eb (P : STab) (r c : ℕ) : Prop := r ≤ c ∧ c < r + ln_eb P r
def cv_eb (P : STab) (r c : ℕ) : ℕ := ev_eb P r (c - r)

structure Valid_eb (P : STab) : Prop where
  pos : ∀ r < P.length, 0 < ln_eb P r
  shape : ∀ r, r + 1 < P.length → ln_eb P (r + 1) < ln_eb P r
  row : ∀ r t, t + 1 < ln_eb P r → ev_eb P r t < ev_eb P r (t + 1)
  col : ∀ r t, t < ln_eb P (r + 1) → ev_eb P r (t + 1) < ev_eb P (r + 1) t

theorem ln_ge_eb {P : STab} {r : ℕ} (h : P.length ≤ r) : ln_eb P r = 0 := by
  simp [ln_eb, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem lt_len_of_ln_eb {P : STab} {r : ℕ} (h : 0 < ln_eb P r) : r < P.length := by
  by_contra hc; rw [ln_ge_eb (by omega)] at h; omega

theorem In_len_eb {P : STab} {r c : ℕ} (h : In_eb P r c) : r < P.length :=
  lt_len_of_ln_eb (by unfold In_eb at h; omega)

theorem ln_anti_eb {P : STab} (hV : Valid_eb P) :
    ∀ d r, r + d < P.length → ln_eb P (r + d) + d ≤ ln_eb P r := by
  intro d
  induction d with
  | zero => intro r _; simp
  | succ d ih =>
    intro r h
    have := ih r (by omega)
    have := hV.shape (r + d) (by omega)
    rw [show r + (d + 1) = r + d + 1 by omega]; omega

theorem In_up_eb {P : STab} (hV : Valid_eb P) {r r' c : ℕ} (h : In_eb P r' c) (hr : r ≤ r') :
    In_eb P r c := by
  have hl := In_len_eb h
  have := ln_anti_eb hV (r' - r) r (by omega)
  rw [show r + (r' - r) = r' by omega] at this
  unfold In_eb at h ⊢; omega

theorem ev_row_lt_eb {P : STab} (hV : Valid_eb P) (r : ℕ) :
    ∀ d t, t + d + 1 < ln_eb P r → ev_eb P r t < ev_eb P r (t + d + 1) := by
  intro d
  induction d with
  | zero => intro t h; exact hV.row r t h
  | succ d ih =>
    intro t h
    have := ih t (by omega)
    have := hV.row r (t + d + 1) (by omega)
    rw [show t + (d + 1) + 1 = t + d + 1 + 1 by omega]; omega

theorem row_lt_eb {P : STab} (hV : Valid_eb P) {r c c' : ℕ} (h : In_eb P r c') (hrc : r ≤ c)
    (hcc : c < c') : cv_eb P r c < cv_eb P r c' := by
  unfold cv_eb In_eb at *
  have := ev_row_lt_eb hV r (c' - c - 1) (c - r) (by omega)
  rw [show c - r + (c' - c - 1) + 1 = c' - r by omega] at this; exact this

theorem col_step_eb {P : STab} (hV : Valid_eb P) {r c : ℕ} (h : In_eb P (r + 1) c) :
    cv_eb P r c < cv_eb P (r + 1) c := by
  unfold cv_eb In_eb at *
  have := hV.col r (c - (r + 1)) (by omega)
  rwa [show c - (r + 1) + 1 = c - r by omega] at this

theorem col_lt_eb {P : STab} (hV : Valid_eb P) :
    ∀ d r c, In_eb P (r + d + 1) c → cv_eb P r c < cv_eb P (r + d + 1) c := by
  intro d
  induction d with
  | zero => intro r c h; exact col_step_eb hV h
  | succ d ih =>
    intro r c h
    have h1 := ih r c (In_up_eb hV h (by omega))
    have h2 := col_step_eb (r := r + d + 1) hV
      (by rw [show r + d + 1 + 1 = r + (d + 1) + 1 by omega]; exact h)
    rw [show r + (d + 1) + 1 = r + d + 1 + 1 by omega]; omega

theorem col_lt'_eb {P : STab} (hV : Valid_eb P) {r r' c : ℕ} (h : In_eb P r' c) (hr : r < r') :
    cv_eb P r c < cv_eb P r' c := by
  have := col_lt_eb hV (r' - r - 1) r c (by rw [show r + (r' - r - 1) + 1 = r' by omega]; exact h)
  rwa [show r + (r' - r - 1) + 1 = r' by omega] at this

/-! ### Setting one cell -/

theorem ln_set_eb (P : STab) (i p r : ℕ) (e : ML) :
    ln_eb (P.set i ((P.getD i []).set p e)) r = ln_eb P r := by
  unfold ln_eb
  rw [getD_set_eb]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h; simp
  · rfl

theorem ev_set_eb (P : STab) (i p r t : ℕ) (e : ML) (hi : i < P.length)
    (hp : p < ln_eb P i) :
    ev_eb (P.set i ((P.getD i []).set p e)) r t = if r = i ∧ t = p then e.1 else ev_eb P r t := by
  unfold ev_eb ln_eb at *
  rw [getD_set_eb]
  by_cases h : r = i
  · subst h
    rw [if_pos ⟨rfl, hi⟩, getD_set_eb]
    by_cases ht : t = p
    · subst ht; rw [if_pos ⟨rfl, hp⟩, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg (fun h => ht h.1.symm), if_neg (fun h => ht h.2)]
  · rw [if_neg (fun h' => h h'.1.symm), if_neg (fun h' => h h'.1)]

theorem length_set_eb (P : STab) (i : ℕ) (x : List ML) : (P.set i x).length = P.length := by
  simp

theorem set_valid_eb {P : STab} (hV : Valid_eb P) {i c : ℕ} (e : ML) (hin : In_eb P i c)
    (hl : i < c → cv_eb P i (c - 1) < e.1)
    (hr : In_eb P i (c + 1) → e.1 < cv_eb P i (c + 1))
    (hu : 0 < i → cv_eb P (i - 1) c < e.1)
    (hd : In_eb P (i + 1) c → e.1 < cv_eb P (i + 1) c) :
    Valid_eb (P.set i ((P.getD i []).set (c - i) e)) := by
  have hi := In_len_eb hin
  have hp : c - i < ln_eb P i := by unfold In_eb at hin; omega
  constructor
  · intro r hr'; rw [ln_set_eb]; exact hV.pos r (by simpa using hr')
  · intro r hr'; rw [ln_set_eb, ln_set_eb]; exact hV.shape r (by simpa using hr')
  · intro r t ht
    rw [ln_set_eb] at ht
    rw [ev_set_eb P i _ r t e hi hp, ev_set_eb P i _ r (t + 1) e hi hp]
    have := hV.row r t ht
    by_cases h1 : r = i
    · subst h1
      by_cases h2 : t = c - r
      · subst h2
        rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega)]
        have := hr (by unfold In_eb at hin ⊢; omega)
        unfold cv_eb at this; rwa [show c + 1 - r = c - r + 1 by unfold In_eb at hin; omega] at this
      · by_cases h3 : t + 1 = c - r
        · rw [if_neg (by omega), if_pos ⟨rfl, h3⟩]
          have := hl (by omega)
          unfold cv_eb at this; rwa [show c - 1 - r = t by omega] at this
        · rw [if_neg (by omega), if_neg (by omega)]; exact this
    · rw [if_neg (by omega), if_neg (by omega)]; exact this
  · intro r t ht
    rw [ln_set_eb] at ht
    rw [ev_set_eb P i _ r (t + 1) e hi hp, ev_set_eb P i _ (r + 1) t e hi hp]
    have := hV.col r t ht
    by_cases h1 : r = i ∧ t + 1 = c - i
    · obtain ⟨rfl, h2⟩ := h1
      simp only [h2, and_self, if_true, show r + 1 ≠ r by omega, false_and, if_false]
      have := hd (by unfold In_eb at hin ⊢; omega)
      unfold cv_eb at this; rwa [show c - (r + 1) = t by omega] at this
    · by_cases h3 : r + 1 = i ∧ t = c - i
      · obtain ⟨h3, rfl⟩ := h3
        subst h3
        simp only [h1, if_false, and_self, if_true]
        have := hu (by omega)
        unfold cv_eb at this
        simp only [Nat.add_sub_cancel] at this
        rwa [show c - r = c - (r + 1) + 1 by unfold In_eb at hin; omega] at this
      · simp only [h1, h3, if_false]; exact this


theorem In_left_eb {P : STab} {r c c' : ℕ} (h : In_eb P r c') (h1 : r ≤ c) (h2 : c ≤ c') :
    In_eb P r c := by unfold In_eb at *; omega

theorem In_set_eb (P : STab) (i p r c : ℕ) (e : ML) :
    In_eb (P.set i ((P.getD i []).set p e)) r c ↔ In_eb P r c := by
  unfold In_eb; rw [ln_set_eb]

theorem cv_set_eb (P : STab) (i c r c' : ℕ) (e : ML) (hin : In_eb P i c) :
    cv_eb (P.set i ((P.getD i []).set (c - i) e)) r c' =
      if r = i ∧ c' - r = c - i then e.1 else cv_eb P r c' := by
  unfold cv_eb
  exact ev_set_eb P i (c - i) r (c' - r) e (In_len_eb hin) (by unfold In_eb at hin; omega)

theorem cv_mem_eb {P : STab} {r c : ℕ} (h : In_eb P r c) : cv_eb P r c ∈ ents_eb P :=
  mem_ents_eb (In_len_eb h) (getD_mem_eb _ (0, false) (c - r) (by unfold In_eb ln_eb at h; omega))

theorem shape_set_eb (P : STab) (i p : ℕ) (e : ML) :
    shapeOf (P.set i ((P.getD i []).set p e)) = shapeOf P := by
  unfold shapeOf
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split_ifs with h
  · subst h; simp [List.getElem?_eq_getElem (by simpa using h2)]
  · rfl

/-! ### Appending a cell -/

theorem getD_appendAt_eb (P : STab) (i r : ℕ) (e : ML) (hi : i ≤ P.length) :
    (appendAt P i e).getD r [] = if r = i then P.getD i [] ++ [e] else P.getD r [] := by
  unfold appendAt
  split_ifs with h1 h2 h2
  · subst h2; rw [getD_set_eb, if_pos ⟨rfl, h1⟩]
  · rw [getD_set_eb, if_neg (fun h => h2 h.1.symm)]
  · subst h2
    have : r = P.length := by omega
    subst this
    rw [getD_concat_eb, if_pos rfl]
    simp [List.getD_eq_getElem?_getD]
  · rw [getD_concat_eb, if_neg (by omega)]

theorem ln_appendAt_eb (P : STab) (i r : ℕ) (e : ML) (hi : i ≤ P.length) :
    ln_eb (appendAt P i e) r = ln_eb P r + if r = i then 1 else 0 := by
  unfold ln_eb; rw [getD_appendAt_eb P i r e hi]
  split_ifs with h
  · subst h; simp
  · simp

theorem ev_appendAt_eb (P : STab) (i r t : ℕ) (e : ML) (hi : i ≤ P.length) :
    ev_eb (appendAt P i e) r t = if r = i ∧ t = ln_eb P i then e.1 else ev_eb P r t := by
  unfold ev_eb ln_eb; rw [getD_appendAt_eb P i r e hi]
  by_cases h : r = i
  · subst h; rw [if_pos rfl, getD_concat_eb]
    by_cases ht : t = (P.getD r []).length
    · rw [if_pos ht, if_pos ⟨rfl, ht⟩]
    · rw [if_neg ht, if_neg (fun h => ht h.2)]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

theorem length_appendAt_eb (P : STab) (i : ℕ) (e : ML) (hi : i ≤ P.length) :
    (appendAt P i e).length = if i < P.length then P.length else P.length + 1 := by
  unfold appendAt; split_ifs <;> simp

theorem append_valid_eb {P : STab} (hV : Valid_eb P) {i : ℕ} (e : ML) (hi : i ≤ P.length)
    (hs : 0 < i → In_eb P (i - 1) (i + ln_eb P i))
    (hl : 0 < ln_eb P i → ev_eb P i (ln_eb P i - 1) < e.1)
    (hu : 0 < i → cv_eb P (i - 1) (i + ln_eb P i) < e.1) :
    Valid_eb (appendAt P i e) := by
  have hlen := length_appendAt_eb P i e hi
  constructor
  · intro r hr
    rw [ln_appendAt_eb P i r e hi]
    by_cases h : r = i
    · simp [h]
    · rw [if_neg h]; apply hV.pos; split_ifs at hlen <;> omega
  · intro r hr
    rw [ln_appendAt_eb P i r e hi, ln_appendAt_eb P i (r + 1) e hi]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl, if_neg (by omega)]
      by_cases h2 : r + 1 < P.length
      · have := hV.shape r h2; omega
      · rw [ln_ge_eb (by omega)]; omega
    · by_cases h3 : r + 1 = i
      · subst h3
        rw [if_neg h, if_pos rfl]
        have := hs (by omega)
        unfold In_eb at this; simp only [Nat.add_sub_cancel] at this; omega
      · rw [if_neg h, if_neg h3]; apply hV.shape; split_ifs at hlen <;> omega
  · intro r t ht
    rw [ln_appendAt_eb P i r e hi] at ht
    rw [ev_appendAt_eb P i r t e hi, ev_appendAt_eb P i r (t + 1) e hi]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl] at ht
      by_cases h2 : t + 1 = ln_eb P r
      · rw [if_neg (by omega), if_pos ⟨rfl, h2⟩]
        have := hl (by omega); rwa [show ln_eb P r - 1 = t by omega] at this
      · rw [if_neg (by omega), if_neg (by omega)]; exact hV.row r t (by omega)
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
      rw [if_neg h] at ht; exact hV.row r t (by omega)
  · intro r t ht
    rw [ln_appendAt_eb P i (r + 1) e hi] at ht
    rw [ev_appendAt_eb P i r (t + 1) e hi, ev_appendAt_eb P i (r + 1) t e hi]
    by_cases h : r + 1 = i
    · subst h
      rw [if_pos rfl] at ht
      rw [if_neg (by omega)]
      by_cases h2 : t = ln_eb P (r + 1)
      · rw [if_pos ⟨rfl, h2⟩]
        have := hu (by omega)
        unfold cv_eb at this; simp only [Nat.add_sub_cancel] at this
        rwa [show r + 1 + ln_eb P (r + 1) - r = t + 1 by omega] at this
      · rw [if_neg (fun h' => h2 h'.2)]; exact hV.col r t (by omega)
    · rw [if_neg h] at ht
      have e2 : ¬ (r + 1 = i ∧ t = ln_eb P i) := fun h' => h h'.1
      rw [if_neg e2]
      simp only [add_zero] at ht
      by_cases h3 : r = i
      · subst h3
        have hp := lt_len_of_ln_eb (P := P) (r := r + 1) (by omega)
        have := hV.shape r hp
        have hne : ¬ (r = r ∧ t + 1 = ln_eb P r) := fun h' => by omega
        rw [if_neg hne]; exact hV.col r t ht
      · have e3 : ¬ (r = i ∧ t + 1 = ln_eb P i) := fun h' => h3 h'.1
        rw [if_neg e3]; exact hV.col r t ht

theorem shape_appendAt_eb (P : STab) (i : ℕ) (e : ML) :
    shapeOf (appendAt P i e) = (if i < P.length then (shapeOf P).set i ((P.getD i []).length + 1)
      else shapeOf P ++ [1]) := by
  unfold appendAt shapeOf
  split_ifs with h
  · simp [List.map_set]
  · simp

/-! ### `colRows` is an initial segment -/

theorem filter_range_prefix_eb (p : ℕ → Bool) (hp : ∀ r r', r' ≤ r → p r → p r') :
    ∀ n, (List.range n).filter p = List.range ((List.range n).filter p).length := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : p n
    · have : (List.range n).filter p = List.range n := by
        rw [List.filter_eq_self]; intro a ha; exact hp n a (by simp at ha; omega) h
      simp [h, this, List.range_succ]
    · simp only [List.filter_cons, h, List.filter_nil, List.append_nil]
      simpa using ih

theorem mem_colRows_iff_eb (P : STab) (r c : ℕ) : r ∈ colRows P c ↔ In_eb P r c := by
  simp only [colRows, List.mem_filter, List.mem_range, decide_eq_true_eq, In_eb, ln_eb]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; refine ⟨lt_len_of_ln_eb (P := P) (r := r) (by unfold ln_eb; omega), h⟩

theorem colRows_range_eb {P : STab} (hV : Valid_eb P) (c : ℕ) :
    colRows P c = List.range (colRows P c).length := by
  unfold colRows
  apply filter_range_prefix_eb
  intro r r' hr h
  simp only [decide_eq_true_eq] at h ⊢
  have := In_up_eb hV (r := r') (r' := r) (c := c) (by unfold In_eb ln_eb; omega) hr
  unfold In_eb ln_eb at this; omega

theorem In_iff_lt_eb {P : STab} (hV : Valid_eb P) (r c : ℕ) :
    In_eb P r c ↔ r < (colRows P c).length := by
  rw [← mem_colRows_iff_eb]
  conv_lhs => rw [colRows_range_eb hV c]
  simp

theorem head_filter_range_eb {m r : ℕ} {q : ℕ → Bool} (h : ((List.range m).filter q).head? = some r) :
    r < m ∧ q r = true ∧ ∀ r' < r, q r' = false := by
  have hm := List.mem_of_mem_head? h
  simp only [List.mem_filter, List.mem_range] at hm
  refine ⟨hm.1, hm.2, fun r' hr' => ?_⟩
  by_contra hq
  simp only [Bool.not_eq_false] at hq
  have hs : ((List.range m).filter q).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  obtain ⟨l, hl⟩ : ∃ l, (List.range m).filter q = r :: l := by
    cases hc : (List.range m).filter q with
    | nil => rw [hc] at h; simp at h
    | cons a l => rw [hc] at h; simp at h; subst h; exact ⟨l, rfl⟩
  have hmem : r' ∈ (List.range m).filter q := by
    simp only [List.mem_filter, List.mem_range]; exact ⟨by omega, hq⟩
  rw [hl] at hmem hs
  rcases List.mem_cons.mp hmem with h1 | h1
  · omega
  · have := List.rel_of_pairwise_cons hs h1; omega

theorem getLast_range_eb (m : ℕ) :
    (match (List.range m).getLast? with
      | some r => r + 1
      | none => 0) = m := by
  cases m with
  | zero => simp
  | succ m => rw [List.getLast?_range]; simp


/-! ### Preconditions along the bumping route -/

def RowPre_eb (P : STab) (v i : ℕ) : Prop :=
  i = 0 ∨ ∃ j0, i ≤ j0 ∧ In_eb P (i - 1) j0 ∧
    (∀ c, i - 1 ≤ c → c ≤ j0 → cv_eb P (i - 1) c < v) ∧ (In_eb P i j0 → v < cv_eb P i j0)

def ColPre_eb (P : STab) (v c : ℕ) : Prop :=
  ∃ r0, r0 + 1 ≤ c ∧ In_eb P r0 (c - 1) ∧ (∀ r ≤ r0, cv_eb P r (c - 1) < v) ∧
    (In_eb P r0 c → v < cv_eb P r0 c)

def Pre_eb : Mode → STab → ℕ → ℕ → Prop
  | .row => RowPre_eb
  | .col => ColPre_eb

theorem lt_of_le_ne_eb {a b : ℕ} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by omega

/-- Validity is preserved by one step; the route conditions propagate. -/
theorem step_valid_eb (P : STab) (val : ML) (m : Mode) (i : ℕ) (hV : Valid_eb P)
    (hval : val.1 ∉ ents_eb P) (hpre : Pre_eb m P val.1 i) :
    (∀ P' r, step_eb P val m i = .done P' r →
      Valid_eb P' ∧ P' = appendAt P r val ∧ r ≤ P.length) ∧
    (∀ P' v m' i', step_eb P val m i = .cont P' v m' i' →
      Valid_eb P' ∧ Pre_eb m' P' v.1 i' ∧ shapeOf P' = shapeOf P) := by
  have hne : ∀ r c, In_eb P r c → cv_eb P r c ≠ val.1 := fun r c h he =>
    hval (he ▸ cv_mem_eb h)
  cases m with
  | row =>
    simp only [Pre_eb, RowPre_eb] at hpre
    simp only [step_eb]
    by_cases h : P.length ≤ i
    · simp only [h, if_true]
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd
      have hiL : i = P.length := by
        rcases hpre with h0 | ⟨j0, -, hin, -⟩
        · omega
        · have := In_len_eb hin; omega
      have hln : ln_eb P i = 0 := ln_ge_eb h
      have hA : P ++ [[val]] = appendAt P i val := by
        unfold appendAt; rw [if_neg (by omega)]
      rw [hA]
      refine ⟨?_, rfl, by omega⟩
      apply append_valid_eb hV val (by omega)
      · intro hi0
        rcases hpre with h0 | ⟨j0, hij, hin, -⟩
        · omega
        · rw [hln]; exact In_left_eb hin (by omega) (by omega)
      · rw [hln]; intro h; omega
      · intro hi0
        rcases hpre with h0 | ⟨j0, hij, hin, hc, -⟩
        · omega
        · rw [hln]; exact hc i (by omega) (by omega)
    · simp only [h, if_false]
      have hi : i < P.length := by omega
      cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
      | none =>
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
        cases hd
        have hall := findIdx_none_eb hf
        have hlt : ∀ t, t < ln_eb P i → ev_eb P i t < val.1 := by
          intro t ht
          have := hall _ (getD_mem_eb _ (0, false) t ht)
          simp only [decide_eq_false_iff_not, not_lt] at this
          have h2 := hne i (i + t) ⟨by omega, by omega⟩
          unfold cv_eb at h2; simp only [Nat.add_sub_cancel_left] at h2
          exact lt_of_le_ne_eb this h2
        have hA : P.set i (P.getD i [] ++ [val]) = appendAt P i val := by
          unfold appendAt; rw [if_pos hi]
        rw [hA]
        refine ⟨?_, rfl, by omega⟩
        have hj0 : ∀ j0, i ≤ j0 → In_eb P i j0 → val.1 < cv_eb P i j0 → False := by
          intro j0 hij hin hv
          have := hlt (j0 - i) (by unfold In_eb at hin; omega)
          unfold cv_eb at hv; omega
        apply append_valid_eb hV val (by omega)
        · intro hi0
          rcases hpre with h0 | ⟨j0, hij, hin, -, hlast⟩
          · omega
          · have : ¬ In_eb P i j0 := fun h' => hj0 j0 hij h' (hlast h')
            exact In_left_eb hin (by omega) (by unfold In_eb at this; omega)
        · intro hl; exact hlt _ (by omega)
        · intro hi0
          rcases hpre with h0 | ⟨j0, hij, hin, hc, hlast⟩
          · omega
          · have : ¬ In_eb P i j0 := fun h' => hj0 j0 hij h' (hlast h')
            exact hc _ (by omega) (by unfold In_eb at this; omega)
      | some pos =>
        obtain ⟨hpl, hpv, hbef⟩ := findIdx_some_eb hf
        simp only [decide_eq_true_eq] at hpv
        have hpl' : pos < ln_eb P i := hpl
        set c := i + pos with hc
        have hin : In_eb P i c := ⟨by omega, by omega⟩
        have hcp : c - i = pos := by omega
        have hy : ((P.getD i []).getD pos (0, false)).1 = cv_eb P i c := by
          unfold cv_eb ev_eb; rw [hcp]
        have hbef' : ∀ c', i ≤ c' → c' < c → cv_eb P i c' < val.1 := by
          intro c' h1 h2
          have := hbef (c' - i) (by omega)
          simp only [decide_eq_false_iff_not, not_lt] at this
          exact lt_of_le_ne_eb (by unfold cv_eb ev_eb; exact this)
            (hne i c' (In_left_eb hin h1 (by omega)))
        have hset : P.set i ((P.getD i []).set pos val) =
            P.set i ((P.getD i []).set (c - i) val) := by rw [hcp]
        have hV' : Valid_eb (P.set i ((P.getD i []).set (c - i) val)) := by
          apply set_valid_eb hV val hin
          · intro h'; exact hbef' _ (by omega) (by omega)
          · intro h'; have := row_lt_eb hV h' (by omega) (show c < c + 1 by omega); omega
          · intro hi0
            rcases hpre with h0 | ⟨j0, hij, hin0, hc0, hlast⟩
            · omega
            · have hcj : c ≤ j0 := by
                by_contra hcon
                have hj : In_eb P i j0 := In_left_eb hin hij (by omega)
                have := hbef' j0 hij (by omega)
                have := hlast hj; omega
              exact hc0 c (by omega) hcj
          · intro h'; have := col_step_eb hV h'; omega
        have hcv' : ∀ r c', cv_eb (P.set i ((P.getD i []).set (c - i) val)) r c' =
            if r = i ∧ c' - r = c - i then val.1 else cv_eb P r c' :=
          fun r c' => cv_set_eb P i c r c' val hin
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hcn => ?_⟩
        · simp only at hd; split_ifs at hd
        · simp only at hcn
          rw [hset] at hcn
          split_ifs at hcn with h1 h2
          · -- unprimed, diagonal
            cases hcn
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
            have hp0 : pos = 0 := h1.2
            have hci : c = i := by omega
            refine ⟨hV', ?_, shape_set_eb _ _ _ _⟩
            simp only [Pre_eb, ColPre_eb]
            refine ⟨i, by omega, ?_, ?_, ?_⟩
            · rw [In_set_eb]; rw [show i + 1 - 1 = c by omega]; exact hin
            · intro r hr
              rw [show i + 1 - 1 = c by omega, hcv', hy]
              by_cases hri : r = i
              · subst hri; rw [if_pos ⟨rfl, rfl⟩]; exact hpv.trans_eq hy
              · rw [if_neg (fun h' => hri h'.1)]
                exact col_lt'_eb hV hin (by omega)
            · intro h'
              rw [In_set_eb] at h'
              rw [hcv', if_neg (by omega), hy]
              exact row_lt_eb hV h' (by omega) (by omega)
          · -- unprimed, off the diagonal
            cases hcn
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and] at h1 h2
            have hp0 : pos ≠ 0 := h1 h2
            refine ⟨hV', ?_, shape_set_eb _ _ _ _⟩
            simp only [Pre_eb, RowPre_eb]
            right
            refine ⟨c, by omega, ?_, ?_, ?_⟩
            · rw [In_set_eb, show i + 1 - 1 = i by omega]; exact hin
            · intro c' h1' h2'
              rw [show i + 1 - 1 = i by omega] at h1' ⊢
              rw [hcv', hy]
              by_cases hcc : c' = c
              · subst hcc; rw [if_pos ⟨rfl, rfl⟩]; exact hpv.trans_eq hy
              · rw [if_neg (by omega)]; exact row_lt_eb hV hin h1' (by omega)
            · intro h'
              rw [In_set_eb] at h'
              rw [hcv', if_neg (by omega), hy]
              exact col_step_eb hV h'
          · -- primed
            cases hcn
            refine ⟨hV', ?_, shape_set_eb _ _ _ _⟩
            simp only [Pre_eb, ColPre_eb]
            refine ⟨i, by omega, ?_, ?_, ?_⟩
            · rw [In_set_eb, show i + pos + 1 - 1 = c by omega]; exact hin
            · intro r hr
              rw [show i + pos + 1 - 1 = c by omega, hcv', hy]
              by_cases hri : r = i
              · subst hri; rw [if_pos ⟨rfl, rfl⟩]; exact hpv.trans_eq hy
              · rw [if_neg (fun h' => hri h'.1)]
                exact col_lt'_eb hV hin (by omega)
            · intro h'
              rw [In_set_eb] at h'
              rw [hcv', if_neg (by omega), hy]
              exact row_lt_eb hV h' (by omega) (by omega)
  | col =>
    simp only [Pre_eb, ColPre_eb] at hpre
    obtain ⟨r0, hr0c, hin0, hc0, hlast0⟩ := hpre
    simp only [step_eb]
    have hcr := colRows_range_eb hV i
    set m := (colRows P i).length with hm
    have hiff := In_iff_lt_eb hV (c := i)
    rw [← hm] at hiff
    cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
    | none =>
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd
      have hall : ∀ r, In_eb P r i → cv_eb P r i < val.1 := by
        intro r hr
        have hmem : r ∈ colRows P i := (mem_colRows_iff_eb P r i).mpr hr
        have := (List.head?_eq_none_iff.mp hf)
        have h2 : r ∉ List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i) := by
          rw [this]; simp
        simp only [List.mem_filter, hmem, true_and, decide_eq_true_eq, not_lt] at h2
        exact lt_of_le_ne_eb h2 (hne r i hr)
      rw [hcr, getLast_range_eb]
      have hmr0 : m ≤ r0 := by
        by_contra hcon
        have hin : In_eb P r0 i := (hiff r0).mpr (by omega)
        have := hall r0 hin; have := hlast0 hin; omega
      have hinm : In_eb P m (i - 1) := In_up_eb hV hin0 hmr0
      have hnot : ¬ In_eb P m i := fun h' => by have := (hiff m).mp h'; omega
      have hci : i = m + ln_eb P m := by unfold In_eb at hinm hnot; omega
      have hmL : m < P.length := In_len_eb hinm
      refine ⟨?_, rfl, by omega⟩
      apply append_valid_eb hV val (by omega)
      · intro hm0; rw [← hci]; exact (hiff (m - 1)).mpr (by omega)
      · intro hl
        have := hc0 m hmr0
        unfold cv_eb at this; rwa [show i - 1 - m = ln_eb P m - 1 by omega] at this
      · intro hm0; rw [← hci]; exact hall _ ((hiff (m - 1)).mpr (by omega))
    | some r =>
      rw [hcr] at hf
      obtain ⟨hrm, hq, hbef⟩ := head_filter_range_eb hf
      simp only [decide_eq_true_eq] at hq
      have hin : In_eb P r i := (hiff r).mpr hrm
      have hbef' : ∀ r', r' < r → cv_eb P r' i < val.1 := by
        intro r' hr'
        have := hbef r' hr'
        simp only [decide_eq_false_iff_not, not_lt] at this
        have hin' : In_eb P r' i := (hiff r').mpr (by omega)
        exact lt_of_le_ne_eb (by unfold cv_eb ev_eb; exact this) (hne r' i hin')
      have hz : (getE P r i).1 = cv_eb P r i := rfl
      rw [hz] at hq
      have hrr0 : r ≤ r0 := by
        by_contra hcon
        have hin' : In_eb P r0 i := (hiff r0).mpr (by omega)
        have := hbef' r0 (by omega); have := hlast0 hin'; omega
      have hV' : Valid_eb (P.set r ((P.getD r []).set (i - r) val)) := by
        apply set_valid_eb hV val hin
        · intro h'; exact hc0 r hrr0
        · intro h'; have := row_lt_eb hV h' (by unfold In_eb at hin; omega)
            (show i < i + 1 by omega); omega
        · intro h'; exact hbef' _ (by omega)
        · intro h'; have := col_step_eb hV h'; omega
      have hcv' : ∀ r' c', cv_eb (P.set r ((P.getD r []).set (i - r) val)) r' c' =
          if r' = r ∧ c' - r' = i - r then val.1 else cv_eb P r' c' :=
        fun r' c' => cv_set_eb P r i r' c' val hin
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hcn => ?_⟩
      · simp only at hd; split_ifs at hd
      · simp only at hcn
        split_ifs at hcn with h1
        · cases hcn
          refine ⟨hV', ?_, shape_set_eb _ _ _ _⟩
          simp only [Pre_eb, ColPre_eb]
          refine ⟨r, by unfold In_eb at hin; omega, ?_, ?_, ?_⟩
          · rw [In_set_eb, show i + 1 - 1 = i by omega]; exact hin
          · intro r' hr'
            rw [show i + 1 - 1 = i by omega, hcv', hz]
            by_cases hrr : r' = r
            · subst hrr; rw [if_pos ⟨rfl, rfl⟩]; exact hq
            · rw [if_neg (fun h' => hrr h'.1)]
              exact col_lt'_eb hV hin (by omega)
          · intro h'
            rw [In_set_eb] at h'
            rw [hcv', if_neg (by unfold In_eb at hin; omega), hz]
            exact row_lt_eb hV h' (by unfold In_eb at hin; omega) (by omega)
        · cases hcn
          refine ⟨hV', ?_, shape_set_eb _ _ _ _⟩
          simp only [Pre_eb, RowPre_eb]
          right
          refine ⟨i, by omega, ?_, ?_, ?_⟩
          · rw [In_set_eb, show r + 1 - 1 = r by omega]; exact hin
          · intro c' h1' h2'
            rw [show r + 1 - 1 = r by omega] at h1' ⊢
            rw [hcv', hz]
            by_cases hcc : c' = i
            · subst hcc; rw [if_pos ⟨rfl, rfl⟩]; exact hq
            · rw [if_neg (by omega)]; exact row_lt_eb hV hin h1' (by omega)
          · intro h'
            rw [In_set_eb] at h'
            rw [hcv', if_neg (by omega), hz]
            exact col_step_eb hV h'

/-! ### Restriction to the letters `≤ k` -/

/-- Entries `≤ k` of a row. -/
def fk_eb (k : ℕ) (row : List ML) : List ML := row.filter fun e => decide (e.1 ≤ k)

/-- The subtableau of entries `≤ k`. -/
def R_eb (k : ℕ) (P : STab) : STab := (P.map (fk_eb k)).filter (· ≠ [])

theorem mem_take_getD_eb {α : Type*} {l : List α} {n : ℕ} {a : α} (d : α) (h : a ∈ l.take n) :
    ∃ t, t < n ∧ t < l.length ∧ a = l.getD t d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp h
  exact ⟨j, by omega, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩

theorem mem_drop_getD_eb {α : Type*} {l : List α} {n : ℕ} {a : α} (d : α) (h : a ∈ l.drop n) :
    ∃ t, n ≤ t ∧ t < l.length ∧ a = l.getD t d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp h
  exact ⟨n + j, by omega, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩

theorem getD_take_eb {α : Type*} (l : List α) (n t : ℕ) (d : α) (h : t < n) :
    (l.take n).getD t d = l.getD t d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem fk_take_eq_eb (k : ℕ) (row : List ML) (pos : ℕ)
    (h1 : ∀ t, t < pos → t < row.length → (row.getD t (0, false)).1 ≤ k)
    (h2 : ∀ t, pos ≤ t → t < row.length → k < (row.getD t (0, false)).1) :
    fk_eb k row = row.take pos := by
  unfold fk_eb
  conv_lhs => rw [← List.take_append_drop pos row]
  rw [List.filter_append]
  have e1 : (row.take pos).filter (fun e => decide (e.1 ≤ k)) = row.take pos := by
    rw [List.filter_eq_self]; intro a ha
    obtain ⟨t, ht1, ht2, rfl⟩ := mem_take_getD_eb (0, false) ha
    simpa using h1 t ht1 ht2
  have e2 : (row.drop pos).filter (fun e => decide (e.1 ≤ k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha
    obtain ⟨t, ht1, ht2, rfl⟩ := mem_drop_getD_eb (0, false) ha
    have := h2 t ht1 ht2; intro hc; simp only [decide_eq_true_eq] at hc; omega
  rw [e1, e2, List.append_nil]

theorem fk_set_gt_eb (k : ℕ) (row : List ML) (pos : ℕ) (a : ML) (hp : pos < row.length)
    (h1 : ∀ t, t < pos → (row.getD t (0, false)).1 ≤ k) (ha : a.1 ≤ k)
    (h2 : ∀ t, pos < t → t < row.length → k < (row.getD t (0, false)).1) :
    fk_eb k (row.set pos a) = row.take pos ++ [a] := by
  unfold fk_eb
  rw [List.set_eq_take_append_cons_drop, if_pos hp, List.filter_append, List.filter_cons]
  have e1 : (row.take pos).filter (fun e => decide (e.1 ≤ k)) = row.take pos := by
    rw [List.filter_eq_self]; intro b hb
    obtain ⟨t, ht1, ht2, rfl⟩ := mem_take_getD_eb (0, false) hb
    simpa using h1 t ht1
  have e2 : (row.drop (pos + 1)).filter (fun e => decide (e.1 ≤ k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro b hb
    obtain ⟨t, ht1, ht2, rfl⟩ := mem_drop_getD_eb (0, false) hb
    have := h2 t (by omega) ht2; intro hc; simp only [decide_eq_true_eq] at hc; omega
  rw [e1, e2]; simp [ha]

theorem fk_set_le_eb (k : ℕ) (row : List ML) (pos : ℕ) (a : ML) (hp : pos < row.length)
    (h1 : ∀ t, t < pos → (row.getD t (0, false)).1 ≤ k) (ha : a.1 ≤ k)
    (h2 : (row.getD pos (0, false)).1 ≤ k) :
    fk_eb k (row.set pos a) = (fk_eb k row).set pos a := by
  have e1 : (row.take pos).filter (fun e => decide (e.1 ≤ k)) = row.take pos := by
    rw [List.filter_eq_self]; intro b hb
    obtain ⟨t, ht1, ht2, rfl⟩ := mem_take_getD_eb (0, false) hb
    simpa using h1 t ht1
  have e3 : row = row.take pos ++ (row.getD pos (0, false)) :: row.drop (pos + 1) := by
    rw [List.getD_eq_getElem _ _ hp]; simp
  have hl : (row.take pos).length = pos := by simp; omega
  unfold fk_eb
  rw [List.set_eq_take_append_cons_drop, if_pos hp, List.filter_append, List.filter_cons, e1]
  conv_rhs => rw [e3, List.filter_append, List.filter_cons, e1]
  simp only [ha, h2, decide_true, if_true]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self]
  rfl

theorem fk_concat_eb (k : ℕ) (row : List ML) (a : ML) (ha : a.1 ≤ k) :
    fk_eb k (row ++ [a]) = fk_eb k row ++ [a] := by
  simp [fk_eb, ha]

theorem filter_prefix_eb {α : Type*} (p : α → Bool) (d : α) : ∀ (l : List α),
    (∀ t, t + 1 < l.length → p (l.getD (t + 1) d) = true → p (l.getD t d) = true) →
    ∃ n, n ≤ l.length ∧ l.filter p = l.take n ∧ (∀ t, t < n → p (l.getD t d) = true) ∧
      (∀ t, n ≤ t → t < l.length → p (l.getD t d) = false) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp, by simp, by intro t h; omega, by intro t _ h; simp at h⟩
  | cons a l ih =>
    intro hmono
    have hmono' : ∀ t, t + 1 < l.length → p (l.getD (t + 1) d) = true → p (l.getD t d) = true := by
      intro t ht hp
      have := hmono (t + 1) (by simpa using ht)
      simpa using this hp
    by_cases ha : p a = true
    · obtain ⟨n, hn, hf, h1, h2⟩ := ih hmono'
      refine ⟨n + 1, by simpa using hn, by simp [List.filter_cons, ha, hf], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa using ha
        | succ s => simpa using h1 s (by omega)
      · intro t ht htl
        cases t with
        | zero => omega
        | succ s => simpa using h2 s (by omega) (by simpa using htl)
    · have hall : ∀ t, t < (a :: l).length → p ((a :: l).getD t d) = false := by
        intro t
        induction t with
        | zero => intro _; simpa using ha
        | succ s ihs =>
          intro hs
          by_contra hc
          have := hmono s hs (by simpa using hc)
          rw [ihs (by omega)] at this; exact Bool.noConfusion this
      refine ⟨0, by simp, ?_, by intro t h; omega, fun t _ ht => hall t ht⟩
      rw [List.take_zero, List.filter_eq_nil_iff]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have := hall j hj
      rw [List.getD_eq_getElem _ _ hj] at this
      simp [this]

/-- Number of entries `≤ k` in row `r`. -/
def nk_eb (k : ℕ) (P : STab) (r : ℕ) : ℕ := (fk_eb k (P.getD r [])).length

theorem fk_spec_eb {P : STab} (hV : Valid_eb P) (k r : ℕ) :
    nk_eb k P r ≤ ln_eb P r ∧ fk_eb k (P.getD r []) = (P.getD r []).take (nk_eb k P r) ∧
    (∀ t, t < nk_eb k P r → ev_eb P r t ≤ k) ∧
    (∀ t, nk_eb k P r ≤ t → t < ln_eb P r → k < ev_eb P r t) := by
  obtain ⟨n, hn, hf, h1, h2⟩ := filter_prefix_eb (fun e : ML => decide (e.1 ≤ k)) (0, false)
    (P.getD r []) (by
      intro t ht hp
      have := hV.row r t ht
      simp only [decide_eq_true_eq] at hp ⊢
      unfold ev_eb at this; omega)
  have hnk : nk_eb k P r = n := by
    unfold nk_eb fk_eb; rw [hf]; simp; exact hn
  rw [hnk]
  refine ⟨hn, hf, ?_, ?_⟩
  · intro t ht; simpa [ev_eb] using h1 t ht
  · intro t ht htl; have := h2 t ht htl; simp only [decide_eq_false_iff_not, not_le] at this
    exact this

theorem nk_zero_succ_eb {P : STab} (hV : Valid_eb P) (k r : ℕ) (h : nk_eb k P r = 0) :
    nk_eb k P (r + 1) = 0 := by
  by_contra hc
  obtain ⟨hn1, -, h1, -⟩ := fk_spec_eb hV k (r + 1)
  obtain ⟨-, -, -, h2⟩ := fk_spec_eb hV k r
  have hl : r + 1 < P.length := lt_len_of_ln_eb (by omega)
  have a1 := h1 0 (by omega)
  have a2 := hV.col r 0 (by omega)
  simp only [zero_add] at a2
  have a3 := hV.shape r hl
  have a4 := h2 1 (by omega) (by omega)
  omega

theorem getD_filter_ne_eb {α : Type*} : ∀ (L : List (List α)),
    (∀ r, L.getD r [] = [] → L.getD (r + 1) [] = []) →
    ∀ r, (L.filter (· ≠ [])).getD r [] = L.getD r [] := by
  intro L
  induction L with
  | nil => intro _ r; simp
  | cons x L ih =>
    intro hprop r
    have hprop' : ∀ r, L.getD r [] = [] → L.getD (r + 1) [] = [] := by
      intro r hr; simpa using hprop (r + 1) (by simpa using hr)
    by_cases hx : x = []
    · have hall : ∀ r, L.getD r [] = [] := by
        intro r
        induction r with
        | zero => simpa using hprop 0 (by simpa using hx)
        | succ s ihs => exact hprop' s ihs
      have e : (x :: L).filter (· ≠ []) = L.filter (· ≠ []) := by simp [List.filter_cons, hx]
      rw [e, ih hprop' r, hall r]
      cases r with
      | zero => simp [hx]
      | succ s => simpa using (hall s).symm
    · have e : (x :: L).filter (· ≠ []) = x :: L.filter (· ≠ []) := by
        simp [List.filter_cons, hx]
      rw [e]
      cases r with
      | zero => simp
      | succ s => simpa using ih hprop' s

theorem getD_map_fk_eb (k : ℕ) (P : STab) (r : ℕ) :
    (P.map (fk_eb k)).getD r [] = fk_eb k (P.getD r []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[r]? <;> simp [fk_eb]

theorem R_getD_eb {P : STab} (hV : Valid_eb P) (k r : ℕ) :
    (R_eb k P).getD r [] = fk_eb k (P.getD r []) := by
  unfold R_eb
  rw [getD_filter_ne_eb, getD_map_fk_eb]
  intro r hr
  rw [getD_map_fk_eb] at hr ⊢
  have := nk_zero_succ_eb hV k r (by unfold nk_eb; rw [hr]; rfl)
  unfold nk_eb at this
  exact List.length_eq_zero_iff.mp this

theorem R_ne_eb (k : ℕ) (P : STab) : ∀ x ∈ R_eb k P, x ≠ [] := by
  intro x hx
  simp only [R_eb, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

theorem ext_rows_eb (X Y : STab) (hX : ∀ x ∈ X, x ≠ []) (hY : ∀ x ∈ Y, x ≠ [])
    (h : ∀ r, X.getD r [] = Y.getD r []) : X = Y := by
  have hl : X.length = Y.length := by
    rcases Nat.lt_trichotomy X.length Y.length with h1 | h1 | h1
    · exfalso
      have := h X.length
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)] at this
      exact hY _ (getD_mem_eb Y [] _ h1) this.symm
    · exact h1
    · exfalso
      have := h Y.length
      rw [List.getD_eq_getElem?_getD (l := Y), List.getElem?_eq_none (le_refl _)] at this
      exact hX _ (getD_mem_eb X [] _ h1) this
  apply List.ext_getElem hl
  intro n h1 h2
  have := h n
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem lt_len_iff_ne_eb (X : STab) (hX : ∀ x ∈ X, x ≠ []) (i : ℕ) :
    i < X.length ↔ X.getD i [] ≠ [] := by
  constructor
  · intro h; exact hX _ (getD_mem_eb X [] i h)
  · intro h; by_contra hc
    exact h (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)

theorem ln_R_eb {P : STab} (hV : Valid_eb P) (k r : ℕ) : ln_eb (R_eb k P) r = nk_eb k P r := by
  unfold ln_eb nk_eb; rw [R_getD_eb hV]

theorem ev_R_eb {P : STab} (hV : Valid_eb P) (k r t : ℕ) (ht : t < nk_eb k P r) :
    ev_eb (R_eb k P) r t = ev_eb P r t := by
  unfold ev_eb; rw [R_getD_eb hV, (fk_spec_eb hV k r).2.1, getD_take_eb _ _ _ _ ht]

theorem nk_shape_eb {P : STab} (hV : Valid_eb P) (k r : ℕ) (h : 0 < nk_eb k P (r + 1)) :
    nk_eb k P (r + 1) < nk_eb k P r := by
  obtain ⟨hn1, -, h1, -⟩ := fk_spec_eb hV k (r + 1)
  obtain ⟨-, -, -, h2⟩ := fk_spec_eb hV k r
  have hl : r + 1 < P.length := lt_len_of_ln_eb (by omega)
  have a1 := h1 (nk_eb k P (r + 1) - 1) (by omega)
  have a2 := hV.col r (nk_eb k P (r + 1) - 1) (by omega)
  have a3 := hV.shape r hl
  by_contra hc
  have a4 := h2 (nk_eb k P (r + 1) - 1 + 1) (by omega) (by omega)
  omega

theorem R_valid_eb {P : STab} (hV : Valid_eb P) (k : ℕ) : Valid_eb (R_eb k P) := by
  have hpos : ∀ r, r < (R_eb k P).length → 0 < nk_eb k P r := by
    intro r hr
    have := (lt_len_iff_ne_eb _ (R_ne_eb k P) r).mp hr
    rw [R_getD_eb hV] at this
    unfold nk_eb; exact List.length_pos_iff.mpr this
  constructor
  · intro r hr; rw [ln_R_eb hV]; exact hpos r hr
  · intro r hr; rw [ln_R_eb hV, ln_R_eb hV]; exact nk_shape_eb hV k r (hpos _ hr)
  · intro r t ht
    rw [ln_R_eb hV] at ht
    rw [ev_R_eb hV k r t (by omega), ev_R_eb hV k r (t + 1) ht]
    exact hV.row r t (by have := (fk_spec_eb hV k r).1; omega)
  · intro r t ht
    rw [ln_R_eb hV] at ht
    have := nk_shape_eb hV k r (by omega)
    rw [ev_R_eb hV k r (t + 1) (by omega), ev_R_eb hV k (r + 1) t ht]
    exact hV.col r t (by have := (fk_spec_eb hV k (r + 1)).1; omega)

theorem In_R_eb {P : STab} (hV : Valid_eb P) (k r c : ℕ) :
    In_eb (R_eb k P) r c ↔ In_eb P r c ∧ cv_eb P r c ≤ k := by
  obtain ⟨h0, -, h1, h2⟩ := fk_spec_eb hV k r
  unfold In_eb cv_eb; rw [ln_R_eb hV]
  constructor
  · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, h1 _ (by omega)⟩
  · rintro ⟨⟨a, b⟩, c'⟩
    refine ⟨a, ?_⟩
    by_contra hc
    have := h2 (c - r) (by omega) (by omega); omega

theorem getE_R_eb {P : STab} (hV : Valid_eb P) (k r c : ℕ) (h : In_eb (R_eb k P) r c) :
    getE (R_eb k P) r c = getE P r c := by
  unfold getE
  rw [R_getD_eb hV, (fk_spec_eb hV k r).2.1, getD_take_eb]
  unfold In_eb at h; rw [ln_R_eb hV] at h; omega

theorem findIdx_take_some_eb {row : List ML} {p : ML → Bool} {pos n : ℕ}
    (h : row.findIdx? p = some pos) (hn : pos < n) : (row.take n).findIdx? p = some pos := by
  rw [List.findIdx?_eq_some_iff_getElem] at h ⊢
  obtain ⟨hl, hp, hj⟩ := h
  refine ⟨by simp; omega, by simpa using hp, fun j hjp => by simpa using hj j hjp⟩

theorem findIdx_take_none_eb {row : List ML} {p : ML → Bool} {n : ℕ}
    (h : ∀ t, t < n → t < row.length → p (row.getD t (0, false)) = false) :
    (row.take n).findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨t, ht1, ht2, rfl⟩ := mem_take_getD_eb (0, false) hx
  exact h t ht1 ht2

/-! ### Letters `> k` do not disturb the restriction -/

theorem R_set_same_eb (k : ℕ) (P : STab) (i : ℕ) (x : List ML) (hi : i < P.length)
    (h : fk_eb k x = fk_eb k (P.getD i [])) : R_eb k (P.set i x) = R_eb k P := by
  unfold R_eb
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split_ifs with hn
  · subst hn; rw [h, List.getD_eq_getElem _ _ hi]
  · rfl

theorem fk_set_gt2_eb (k : ℕ) (row : List ML) (pos : ℕ) (a : ML) (hp : pos < row.length)
    (ha : k < a.1) (h2 : k < (row.getD pos (0, false)).1) :
    fk_eb k (row.set pos a) = fk_eb k row := by
  have e3 : row = row.take pos ++ (row.getD pos (0, false)) :: row.drop (pos + 1) := by
    rw [List.getD_eq_getElem _ _ hp]; simp
  unfold fk_eb
  rw [List.set_eq_take_append_cons_drop, if_pos hp, List.filter_append, List.filter_cons]
  conv_rhs => rw [e3, List.filter_append, List.filter_cons]
  have ea : decide (a.1 ≤ k) = false := decide_eq_false (by omega)
  have eb : decide ((row.getD pos (0, false)).1 ≤ k) = false := decide_eq_false (by omega)
  simp only [ea, eb, Bool.false_eq_true, if_false]

theorem R_append_gt_eb (k : ℕ) (P : STab) (a : ML) (ha : k < a.1) :
    R_eb k (P ++ [[a]]) = R_eb k P := by
  simp [R_eb, fk_eb, show ¬ a.1 ≤ k by omega]

theorem R_appendAt_gt_eb (k : ℕ) (P : STab) (r : ℕ) (a : ML) (ha : k < a.1) :
    R_eb k (appendAt P r a) = R_eb k P := by
  unfold appendAt
  split_ifs with h
  · apply R_set_same_eb k P r _ h
    simp [fk_eb, show ¬ a.1 ≤ k by omega]
  · exact R_append_gt_eb k P a ha

theorem stepK_eb (k : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ) (hk : k < val.1) :
    (∀ P' r, step_eb P val m i = .done P' r → R_eb k P' = R_eb k P) ∧
    (∀ P' v m' i', step_eb P val m i = .cont P' v m' i' → R_eb k P' = R_eb k P ∧ k < v.1) := by
  cases m with
  | row =>
    simp only [step_eb]
    by_cases h : P.length ≤ i
    · simp only [h, if_true]
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd; exact R_append_gt_eb k P val hk
    · simp only [h, if_false]
      have hi : i < P.length := by omega
      cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
      | none =>
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
        cases hd
        apply R_set_same_eb k P i _ hi
        simp [fk_eb, show ¬ val.1 ≤ k by omega]
      | some pos =>
        obtain ⟨hpl, hpv, -⟩ := findIdx_some_eb hf
        simp only [decide_eq_true_eq] at hpv
        have key : R_eb k (P.set i ((P.getD i []).set pos val)) = R_eb k P :=
          R_set_same_eb k P i _ hi (fk_set_gt2_eb k _ pos val hpl hk (by omega))
        refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
        · simp only at hd; split_ifs at hd
        · simp only at hc
          split_ifs at hc <;> cases hc <;> exact ⟨key, by (try dsimp only); omega⟩
  | col =>
    simp only [step_eb]
    cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
    | none =>
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => by cases hc⟩
      cases hd; exact R_appendAt_gt_eb k P _ val hk
    | some r =>
      obtain ⟨hr, hz⟩ := head_filter_some_eb hf
      simp only [decide_eq_true_eq] at hz
      obtain ⟨hrl, hrc, hcl⟩ := mem_colRows_eb hr
      have hpl : i - r < (P.getD r []).length := by omega
      have key : R_eb k (P.set r ((P.getD r []).set (i - r) val)) = R_eb k P :=
        R_set_same_eb k P r _ hrl (fk_set_gt2_eb k _ (i - r) val hpl hk (by unfold getE at hz; omega))
      refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
      · simp only at hd; split_ifs at hd
      · simp only at hc
        split_ifs at hc <;> cases hc <;> exact ⟨key, by omega⟩

theorem runK_eb (k : ℕ) : ∀ (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ), k < val.1 →
    R_eb k (mixedInsertAux f P val m i).1 = R_eb k P := by
  intro f
  induction f with
  | zero => intro P val m i _; simp [mixedInsertAux]
  | succ f ih =>
    intro P val m i hk
    rw [mixedInsertAux_succ_eb]
    obtain ⟨hd, hc⟩ := stepK_eb k P val m i hk
    cases hs : step_eb P val m i with
    | done P' r => exact hd P' r hs
    | cont P' v m' i' =>
      obtain ⟨h1, h2⟩ := hc P' v m' i' hs
      simp only [runR_eb]
      rw [ih P' v m' i' h2, h1]

/-! ### Normal forms of a step -/

def rowBump_eb (X : STab) (i pos : ℕ) (val y : ML) : StepR_eb :=
  if !y.2 && pos == 0 then .cont (X.set i ((X.getD i []).set pos val)) (y.1, true) .col (i + 1)
  else if !y.2 then .cont (X.set i ((X.getD i []).set pos val)) y .row (i + 1)
  else .cont (X.set i ((X.getD i []).set pos val)) y .col (i + pos + 1)

theorem row_step_some_eb (X : STab) (val : ML) (i pos : ℕ) (hi : i < X.length)
    (hf : (X.getD i []).findIdx? (fun y => decide (val.1 < y.1)) = some pos) :
    step_eb X val .row i = rowBump_eb X i pos val ((X.getD i []).getD pos (0, false)) := by
  simp only [step_eb, rowBump_eb]
  rw [if_neg (by omega)]
  simp only [hf]

theorem row_step_none_eb (X : STab) (val : ML) (i : ℕ)
    (hf : (X.getD i []).findIdx? (fun y => decide (val.1 < y.1)) = none) :
    step_eb X val .row i = .done (appendAt X i val) i := by
  simp only [step_eb, appendAt]
  by_cases h : X.length ≤ i
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]; simp only [hf]

theorem row_done_eb (X : STab) (val : ML) (i : ℕ) (X' : STab) (r : ℕ)
    (h : step_eb X val .row i = .done X' r) :
    (X.getD i []).findIdx? (fun y => decide (val.1 < y.1)) = none := by
  simp only [step_eb] at h
  by_cases hl : X.length ≤ i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  · rw [if_neg hl] at h
    cases hf : (X.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
    | none => rfl
    | some pos => rw [hf] at h; simp only at h; split_ifs at h

theorem rowBump_form_eb (i pos : ℕ) (val y : ML) : ∃ v m' i', v.1 = y.1 ∧
    ∀ X, rowBump_eb X i pos val y = .cont (X.set i ((X.getD i []).set pos val)) v m' i' := by
  by_cases h1 : (!y.2 && pos == 0) = true
  · exact ⟨(y.1, true), .col, i + 1, rfl, fun X => by unfold rowBump_eb; rw [if_pos h1]⟩
  · by_cases h2 : (!y.2) = true
    · exact ⟨y, .row, i + 1, rfl, fun X => by unfold rowBump_eb; rw [if_neg h1, if_pos h2]⟩
    · exact ⟨y, .col, i + pos + 1, rfl, fun X => by
        unfold rowBump_eb; rw [if_neg h1, if_neg h2]⟩

def colBump_eb (X : STab) (r c : ℕ) (val z : ML) : StepR_eb :=
  if z.2 then .cont (X.set r ((X.getD r []).set (c - r) val)) z .col (c + 1)
  else .cont (X.set r ((X.getD r []).set (c - r) val)) z .row (r + 1)

theorem col_step_some_eb (X : STab) (val : ML) (c r : ℕ)
    (hf : (List.filter (fun r => decide (val.1 < (getE X r c).1)) (colRows X c)).head? = some r) :
    step_eb X val .col c = colBump_eb X r c val (getE X r c) := by
  simp only [step_eb, colBump_eb, hf]

theorem col_step_none_eb (X : STab) (val : ML) (c : ℕ)
    (hf : (List.filter (fun r => decide (val.1 < (getE X r c).1)) (colRows X c)).head? = none) :
    step_eb X val .col c = .done (appendAt X (match (colRows X c).getLast? with
        | some r => r + 1
        | none => 0) val) (match (colRows X c).getLast? with
        | some r => r + 1
        | none => 0) := by
  simp only [step_eb, hf]

theorem colBump_form_eb (r c : ℕ) (val z : ML) : ∃ m' i',
    ∀ X, colBump_eb X r c val z = .cont (X.set r ((X.getD r []).set (c - r) val)) z m' i' := by
  by_cases h1 : z.2 = true
  · exact ⟨.col, c + 1, fun X => by unfold colBump_eb; rw [if_pos h1]⟩
  · exact ⟨.row, r + 1, fun X => by unfold colBump_eb; rw [if_neg h1]⟩

theorem head_filter_range_intro_eb {m r : ℕ} {q : ℕ → Bool} (hr : r < m) (hq : q r = true)
    (hb : ∀ r' < r, q r' = false) : ((List.range m).filter q).head? = some r := by
  cases h : ((List.range m).filter q).head? with
  | none =>
    exfalso
    have := List.head?_eq_none_iff.mp h
    have hm : r ∈ (List.range m).filter q := by simp [hr, hq]
    rw [this] at hm; simp at hm
  | some r2 =>
    obtain ⟨h1, h2, h3⟩ := head_filter_range_eb h
    rcases Nat.lt_trichotomy r2 r with h4 | h4 | h4
    · rw [hb r2 h4] at h2; exact Bool.noConfusion h2
    · rw [h4]
    · rw [h3 r h4] at hq; exact Bool.noConfusion hq

theorem head_filter_range_none_eb {m : ℕ} {q : ℕ → Bool} (hb : ∀ r' < m, q r' = false) :
    ((List.range m).filter q).head? = none := by
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  intro a ha; simp only [List.mem_range] at ha; simp [hb a ha]

theorem mem_set_eb {α : Type*} {l : List α} {i : ℕ} {a x : α} (h : x ∈ l.set i a) :
    x ∈ l ∨ x = a := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem appendAt_ne_eb (X : STab) (i : ℕ) (e : ML) (hX : ∀ x ∈ X, x ≠ []) :
    ∀ x ∈ appendAt X i e, x ≠ [] := by
  intro x hx
  unfold appendAt at hx
  split_ifs at hx
  · rcases mem_set_eb hx with h | h
    · exact hX x h
    · rw [h]; simp
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact hX x h
    · rw [h]; simp

/-- Restriction commutes with appending a letter `≤ k`. -/
theorem R_appendAt_le_eb (k : ℕ) {P : STab} (hV : Valid_eb P) (i : ℕ) (val : ML)
    (hV' : Valid_eb (appendAt P i val)) (hi : i ≤ P.length) (hiQ : i ≤ (R_eb k P).length)
    (hk : val.1 ≤ k) : appendAt (R_eb k P) i val = R_eb k (appendAt P i val) := by
  apply ext_rows_eb _ _ (appendAt_ne_eb _ _ _ (R_ne_eb k P)) (R_ne_eb k _)
  intro r
  rw [R_getD_eb hV', getD_appendAt_eb _ _ _ _ hiQ, getD_appendAt_eb _ _ _ _ hi]
  split_ifs with h
  · rw [fk_concat_eb k _ _ hk, R_getD_eb hV]
  · rw [R_getD_eb hV]

theorem getE_fst_eb (P : STab) (r c : ℕ) : (getE P r c).1 = cv_eb P r c := rfl

/-- Restriction to the letters `≤ k` commutes with one step. -/
theorem step_sim_eb (k : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ) (hV : Valid_eb P)
    (hval : val.1 ∉ ents_eb P) (hpre : Pre_eb m P val.1 i) (hk : val.1 ≤ k) :
    (∀ P' r, step_eb P val m i = .done P' r →
      step_eb (R_eb k P) val m i = .done (R_eb k P') r) ∧
    (∀ P' v m' i', step_eb P val m i = .cont P' v m' i' →
      (v.1 ≤ k → step_eb (R_eb k P) val m i = .cont (R_eb k P') v m' i') ∧
      (k < v.1 → ∃ r, step_eb (R_eb k P) val m i = .done (R_eb k P') r)) := by
  obtain ⟨hvd, hvc⟩ := step_valid_eb P val m i hV hval hpre
  have hQ : ∀ r, (R_eb k P).getD r [] = fk_eb k (P.getD r []) := fun r => R_getD_eb hV k r
  cases m with
  | row =>
    simp only [Pre_eb, RowPre_eb] at hpre
    have hiQ : i ≤ (R_eb k P).length := by
      rcases hpre with h0 | ⟨j0, hij, hin, hc, -⟩
      · omega
      · have h1 := hc (i - 1) (le_refl _) (by omega)
        have hlt : i - 1 < (R_eb k P).length := by
          rw [lt_len_iff_ne_eb _ (R_ne_eb k P), hQ]
          intro he
          have hn0 : nk_eb k P (i - 1) = 0 := by unfold nk_eb; rw [he]; rfl
          have := (fk_spec_eb hV k (i - 1)).2.2.2 0 (by omega) (by unfold In_eb at hin; omega)
          unfold cv_eb at h1; simp only [Nat.sub_self] at h1; omega
        omega
    refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
    · obtain ⟨hV', -, hr⟩ := hvd P' r hd
      have hnone := row_done_eb P val i P' r hd
      rw [row_step_none_eb P val i hnone] at hd
      cases hd
      have hnoneQ : ((R_eb k P).getD i []).findIdx? (fun y => decide (val.1 < y.1)) = none := by
        rw [hQ, List.findIdx?_eq_none_iff]
        intro x hx
        unfold fk_eb at hx
        exact findIdx_none_eb hnone x (List.mem_filter.mp hx).1
      rw [row_step_none_eb _ val i hnoneQ]
      congr 1
      exact R_appendAt_le_eb k hV i val hV' hr hiQ hk
    · obtain ⟨hV', -, -⟩ := hvc P' v m' i' hc
      cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
      | none => rw [row_step_none_eb P val i hf] at hc; cases hc
      | some pos =>
        obtain ⟨hpl, hpv, hbef⟩ := findIdx_some_eb hf
        simp only [decide_eq_true_eq] at hpv
        have hiP : i < P.length := lt_len_of_ln_eb (P := P) (r := i) (by unfold ln_eb; omega)
        rw [row_step_some_eb P val i pos hiP hf] at hc
        obtain ⟨v0, m0, i0, hv0, hform⟩ :=
          rowBump_form_eb i pos val ((P.getD i []).getD pos (0, false))
        rw [hform P] at hc
        cases hc
        have hbefk : ∀ t, t < pos → ((P.getD i []).getD t (0, false)).1 ≤ k := by
          intro t ht
          have := hbef t ht
          simp only [decide_eq_false_iff_not, not_lt] at this
          omega
        obtain ⟨hnk, hfk, hnk1, hnk2⟩ := fk_spec_eb hV k i
        constructor
        · intro hvk
          rw [hv0] at hvk
          have hposnk : pos < nk_eb k P i := by
            by_contra hcon
            have := hnk2 pos (by omega) hpl
            unfold ev_eb at this; omega
          have hiQ' : i < (R_eb k P).length := by
            rw [lt_len_iff_ne_eb _ (R_ne_eb k P), hQ]
            intro he; unfold nk_eb at hposnk; rw [he] at hposnk; simp at hposnk
          have hfQ : ((R_eb k P).getD i []).findIdx? (fun y => decide (val.1 < y.1)) =
              some pos := by
            rw [hQ, hfk]; exact findIdx_take_some_eb hf hposnk
          rw [row_step_some_eb _ val i pos hiQ' hfQ]
          have hy : ((R_eb k P).getD i []).getD pos (0, false) =
              (P.getD i []).getD pos (0, false) := by
            rw [hQ, hfk, getD_take_eb _ _ _ _ hposnk]
          rw [hy, hform (R_eb k P)]
          congr 1
          apply ext_rows_eb _ _ ?_ (R_ne_eb k _)
          · intro r
            rw [R_getD_eb hV', getD_set_eb, getD_set_eb]
            by_cases hri : i = r
            · subst hri
              rw [if_pos ⟨rfl, hiQ'⟩, if_pos ⟨rfl, hiP⟩, hQ]
              exact (fk_set_le_eb k _ pos val hpl hbefk hk hvk).symm
            · rw [if_neg (fun h => hri h.1), if_neg (fun h => hri h.1), hQ]
          · intro x hx
            rcases mem_set_eb hx with h | h
            · exact R_ne_eb k P x h
            · rw [h, hQ]; intro he
              have := congrArg List.length he
              simp only [List.length_set, List.length_nil] at this
              unfold nk_eb at hposnk; omega
        · intro hvk
          rw [hv0] at hvk
          refine ⟨i, ?_⟩
          have hafter : ∀ t, pos ≤ t → t < (P.getD i []).length →
              k < ((P.getD i []).getD t (0, false)).1 := by
            intro t ht htl
            rcases Nat.eq_or_lt_of_le ht with h | h
            · rw [← h]; exact hvk
            · have := ev_row_lt_eb hV i (t - pos - 1) pos (by unfold ln_eb; omega)
              rw [show pos + (t - pos - 1) + 1 = t by omega] at this
              unfold ev_eb at this; omega
          have hfkrow : fk_eb k (P.getD i []) = (P.getD i []).take pos :=
            fk_take_eq_eb k _ pos (fun t ht _ => hbefk t ht) hafter
          have hnoneQ : ((R_eb k P).getD i []).findIdx? (fun y => decide (val.1 < y.1)) =
              none := by
            rw [hQ, hfkrow]
            exact findIdx_take_none_eb (fun t ht _ => hbef t ht)
          rw [row_step_none_eb _ val i hnoneQ]
          congr 1
          apply ext_rows_eb _ _ (appendAt_ne_eb _ _ _ (R_ne_eb k P)) (R_ne_eb k _)
          intro r
          rw [R_getD_eb hV', getD_appendAt_eb _ _ _ _ hiQ, getD_set_eb]
          by_cases hri : i = r
          · subst hri
            rw [if_pos rfl, if_pos ⟨rfl, hiP⟩, hQ, hfkrow]
            exact (fk_set_gt_eb k _ pos val hpl hbefk hk
              (fun t ht htl => hafter t (by omega) htl)).symm
          · rw [if_neg (fun h => hri h.symm), if_neg (fun h => hri h.1), hQ]
  | col =>
    simp only [Pre_eb, ColPre_eb] at hpre
    have hVQ := R_valid_eb hV k
    have hcrP := colRows_range_eb hV i
    have hcrQ := colRows_range_eb hVQ i
    have hiffP := In_iff_lt_eb hV (c := i)
    have hiffQ := In_iff_lt_eb hVQ (c := i)
    have hInQ := fun r => In_R_eb hV k r i
    have hgetE : ∀ r, In_eb (R_eb k P) r i → getE (R_eb k P) r i = getE P r i :=
      fun r h => getE_R_eb hV k r i h
    have hmQle : (colRows (R_eb k P) i).length ≤ (R_eb k P).length := by
      by_contra hcon
      have := (hiffQ ((colRows (R_eb k P) i).length - 1)).mpr (by omega)
      have := In_len_eb this; omega
    refine ⟨fun P' r hd => ?_, fun P' v m' i' hc => ?_⟩
    · obtain ⟨hV', -, hr⟩ := hvd P' r hd
      cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
      | some r1 =>
        rw [col_step_some_eb P val i r1 hf] at hd
        obtain ⟨m0, i0, hform⟩ := colBump_form_eb r1 i val (getE P r1 i)
        rw [hform P] at hd; cases hd
      | none =>
        have hallP : ∀ r, In_eb P r i → cv_eb P r i ≤ val.1 := by
          intro r hr'
          have hmem : r ∈ colRows P i := (mem_colRows_iff_eb P r i).mpr hr'
          have h2 : r ∉ List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i) := by
            rw [List.head?_eq_none_iff.mp hf]; simp
          have h2' : ¬ (val.1 < cv_eb P r i) := fun hlt =>
            h2 (List.mem_filter.mpr ⟨hmem, decide_eq_true hlt⟩)
          exact Nat.le_of_not_lt h2'
        rw [col_step_none_eb P val i hf, hcrP, getLast_range_eb] at hd
        cases hd
        have hmeq : (colRows (R_eb k P) i).length = (colRows P i).length := by
          apply le_antisymm
          · by_contra hcon
            have h1 := (hiffQ (colRows P i).length).mpr (by omega)
            have h2 := ((hInQ _).mp h1).1
            have := (hiffP _).mp h2; omega
          · by_contra hcon
            have h1 := (hiffP (colRows (R_eb k P) i).length).mpr (by omega)
            have h2 := (hInQ _).mpr ⟨h1, by have := hallP _ h1; omega⟩
            have := (hiffQ _).mp h2; omega
        have hfQ : (List.filter (fun r => decide (val.1 < (getE (R_eb k P) r i).1))
            (colRows (R_eb k P) i)).head? = none := by
          rw [hcrQ]
          apply head_filter_range_none_eb
          intro r' hr'
          have hin' := (hiffQ r').mpr hr'
          rw [hgetE r' hin', getE_fst_eb]
          have := hallP r' ((hInQ r').mp hin').1
          simp only [decide_eq_false_iff_not, not_lt]; exact this
        rw [col_step_none_eb _ val i hfQ, hcrQ, getLast_range_eb, hmeq]
        congr 1
        exact R_appendAt_le_eb k hV _ val hV' hr (by rw [← hmeq]; exact hmQle) hk
    · obtain ⟨hV', -, -⟩ := hvc P' v m' i' hc
      cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
      | none => rw [col_step_none_eb P val i hf] at hc; cases hc
      | some r =>
        rw [col_step_some_eb P val i r hf] at hc
        obtain ⟨m0, i0, hform⟩ := colBump_form_eb r i val (getE P r i)
        rw [hform P] at hc
        cases hc
        rw [hcrP] at hf
        obtain ⟨hrm, hq, hbef⟩ := head_filter_range_eb hf
        replace hq : val.1 < cv_eb P r i := of_decide_eq_true hq
        have hin : In_eb P r i := (hiffP r).mpr hrm
        have hri : r ≤ i := hin.1
        have hpl : i - r < (P.getD r []).length := by unfold In_eb ln_eb at hin; omega
        have hbefk : ∀ r', r' < r → In_eb P r' i ∧ cv_eb P r' i ≤ k := by
          intro r' hr'
          have h3 : ¬ (val.1 < cv_eb P r' i) := of_decide_eq_false (hbef r' hr')
          exact ⟨(hiffP r').mpr (by omega), by omega⟩
        have hbefQ : ∀ r', r' < r →
            decide (val.1 < (getE (R_eb k P) r' i).1) = false := by
          intro r' hr'
          rw [hgetE r' ((hInQ r').mpr (hbefk r' hr'))]; exact hbef r' hr'
        have hrowk : ∀ t, t < i - r → ((P.getD r []).getD t (0, false)).1 ≤ k := by
          intro t ht
          have h1 := ev_row_lt_eb hV' r (i - r - t - 1) t (by rw [ln_set_eb]; unfold ln_eb; omega)
          rw [show t + (i - r - t - 1) + 1 = i - r by omega] at h1
          rw [ev_set_eb P r (i - r) r t val (In_len_eb hin) hpl,
            ev_set_eb P r (i - r) r (i - r) val (In_len_eb hin) hpl] at h1
          rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩] at h1
          unfold ev_eb at h1; omega
        constructor
        · intro hvk
          rw [getE_fst_eb] at hvk
          have hinQ : In_eb (R_eb k P) r i := (hInQ r).mpr ⟨hin, hvk⟩
          have hfQ : (List.filter (fun r => decide (val.1 < (getE (R_eb k P) r i).1))
              (colRows (R_eb k P) i)).head? = some r := by
            rw [hcrQ]
            apply head_filter_range_intro_eb ((hiffQ r).mp hinQ)
            · rw [hgetE r hinQ, getE_fst_eb]; exact decide_eq_true hq
            · exact hbefQ
          rw [col_step_some_eb _ val i r hfQ, hgetE r hinQ, hform (R_eb k P)]
          congr 1
          have hrQ : r < (R_eb k P).length := In_len_eb hinQ
          apply ext_rows_eb _ _ ?_ (R_ne_eb k _)
          · intro r'
            rw [R_getD_eb hV', getD_set_eb, getD_set_eb]
            by_cases hrr : r = r'
            · subst hrr
              rw [if_pos ⟨rfl, hrQ⟩, if_pos ⟨rfl, In_len_eb hin⟩, hQ]
              exact (fk_set_le_eb k _ (i - r) val hpl hrowk hk hvk).symm
            · rw [if_neg (fun h => hrr h.1), if_neg (fun h => hrr h.1), hQ]
          · intro x hx
            rcases mem_set_eb hx with h | h
            · exact R_ne_eb k P x h
            · rw [h]; intro he
              have := congrArg List.length he
              simp only [List.length_set, List.length_nil] at this
              have h3 := hinQ.2; unfold ln_eb at h3; omega
        · intro hvk
          rw [getE_fst_eb] at hvk
          refine ⟨r, ?_⟩
          have hnotQ : ¬ In_eb (R_eb k P) r i := fun h => by
            have := ((hInQ r).mp h).2; omega
          have hmQ : (colRows (R_eb k P) i).length = r := by
            apply le_antisymm
            · by_contra hcon; exact hnotQ ((hiffQ r).mpr (by omega))
            · by_contra hcon
              have hlt : (colRows (R_eb k P) i).length < r := by omega
              have h1 := (hInQ _).mpr (hbefk _ hlt)
              have := (hiffQ _).mp h1; omega
          have hfQ : (List.filter (fun r => decide (val.1 < (getE (R_eb k P) r i).1))
              (colRows (R_eb k P) i)).head? = none := by
            rw [hcrQ, hmQ]; exact head_filter_range_none_eb hbefQ
          rw [col_step_none_eb _ val i hfQ, hcrQ, getLast_range_eb, hmQ]
          congr 1
          have hafter : ∀ t, i - r ≤ t → t < (P.getD r []).length →
              k < ((P.getD r []).getD t (0, false)).1 := by
            intro t ht htl
            rcases Nat.eq_or_lt_of_le ht with h | h
            · rw [← h]; exact hvk
            · have := ev_row_lt_eb hV r (t - (i - r) - 1) (i - r) (by unfold ln_eb; omega)
              rw [show i - r + (t - (i - r) - 1) + 1 = t by omega] at this
              unfold cv_eb at hvk; unfold ev_eb at this hvk; omega
          have hfkrow : fk_eb k (P.getD r []) = (P.getD r []).take (i - r) :=
            fk_take_eq_eb k _ (i - r) (fun t ht _ => hrowk t ht) hafter
          apply ext_rows_eb _ _ (appendAt_ne_eb _ _ _ (R_ne_eb k P)) (R_ne_eb k _)
          intro r'
          rw [R_getD_eb hV', getD_appendAt_eb _ _ _ _ (by rw [← hmQ]; exact hmQle), getD_set_eb]
          by_cases hrr : r = r'
          · subst hrr
            rw [if_pos rfl, if_pos ⟨rfl, In_len_eb hin⟩, hQ, hfkrow]
            exact (fk_set_gt_eb k _ (i - r) val hpl hrowk hk
              (fun t ht htl => hafter t (by omega) htl)).symm
          · rw [if_neg (fun h => hrr h.symm), if_neg (fun h => hrr h.1), hQ]

/-! ### Whole insertions -/

theorem nodup_next_eb {P P' : STab} {val v : ML}
    (hp : (ents_eb P' ++ [v.1]).Perm (ents_eb P ++ [val.1])) (hN : (val.1 :: ents_eb P).Nodup) :
    (v.1 :: ents_eb P').Nodup := by
  have h1 : (ents_eb P ++ [val.1]).Nodup := (List.perm_append_singleton _ _).nodup_iff.mpr hN
  have h2 := hp.nodup_iff.mpr h1
  exact (List.perm_append_singleton _ _).nodup_iff.mp h2

theorem bound_next_eb {B : ℕ} {P P' : STab} {val v : ML}
    (hp : (ents_eb P' ++ [v.1]).Perm (ents_eb P ++ [val.1])) (hB : ∀ e ∈ ents_eb P, e ≤ B)
    (hv : val.1 ≤ B) : ∀ e ∈ ents_eb P', e ≤ B := by
  intro e he
  have : e ∈ ents_eb P ++ [val.1] := hp.subset (List.mem_append_left _ he)
  simp only [List.mem_append, List.mem_singleton] at this
  rcases this with h | h
  · exact hB e h
  · omega

/-- Row lengths after adding a cell at the end of row `r`. -/
def incAt_eb (l : List ℕ) (r : ℕ) : List ℕ :=
  if r < l.length then l.set r (l.getD r 0 + 1) else l ++ [1]

theorem shape_appendAt_gen_eb {α : Type*} (X : List (List α)) (r : ℕ) (e : α) :
    shapeOf (appendAt X r e) = incAt_eb (shapeOf X) r := by
  unfold appendAt incAt_eb shapeOf
  simp only [List.length_map]
  split_ifs with h
  · simp [List.map_set, List.getD_eq_getElem?_getD, h]
  · simp

/-- With enough fuel, a mixed insertion keeps the tableau valid and adds one cell, at the end of
  the returned row. -/
theorem run_valid_eb (B : ℕ) : ∀ (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ),
    Valid_eb P → (val.1 :: ents_eb P).Nodup → Pre_eb m P val.1 i →
    (∀ e ∈ ents_eb P, e ≤ B) → val.1 ≤ B → B - val.1 < f →
    Valid_eb (mixedInsertAux f P val m i).1 ∧
      shapeOf (mixedInsertAux f P val m i).1 =
        incAt_eb (shapeOf P) (mixedInsertAux f P val m i).2 := by
  intro f
  induction f with
  | zero => intro P val m i _ _ _ _ _ h; omega
  | succ f ih =>
    intro P val m i hV hN hpre hB hv hf
    rw [mixedInsertAux_succ_eb]
    obtain ⟨hd, hc⟩ := step_content_eb P val m i
    obtain ⟨hvd, hvc⟩ := step_valid_eb P val m i hV (List.nodup_cons.mp hN).1 hpre
    cases hs : step_eb P val m i with
    | done P' r =>
      obtain ⟨hV', hP', -⟩ := hvd P' r hs
      simp only [runR_eb]
      exact ⟨hV', by rw [hP']; exact shape_appendAt_gen_eb P r val⟩
    | cont P' v m' i' =>
      obtain ⟨hp, hlt, hmem⟩ := hc P' v m' i' hs
      obtain ⟨hV', hpre', hsh⟩ := hvc P' v m' i' hs
      have hvB := hB _ hmem
      have := ih P' v m' i' hV' (nodup_next_eb hp hN) hpre' (bound_next_eb hp hB hv) hvB
        (by omega)
      simp only [runR_eb]
      rw [← hsh]; exact this

/-- Restriction to the letters `≤ k` commutes with the insertion of a letter `≤ k`. -/
theorem run_sim_eb (k : ℕ) : ∀ (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ),
    Valid_eb P → (val.1 :: ents_eb P).Nodup → Pre_eb m P val.1 i → val.1 ≤ k →
    R_eb k (mixedInsertAux f P val m i).1 = (mixedInsertAux f (R_eb k P) val m i).1 := by
  intro f
  induction f with
  | zero => intro P val m i _ _ _ _; simp [mixedInsertAux]
  | succ f ih =>
    intro P val m i hV hN hpre hk
    rw [mixedInsertAux_succ_eb, mixedInsertAux_succ_eb]
    obtain ⟨hd, hc⟩ := step_content_eb P val m i
    obtain ⟨hvd, hvc⟩ := step_valid_eb P val m i hV (List.nodup_cons.mp hN).1 hpre
    obtain ⟨hsd, hsc⟩ := step_sim_eb k P val m i hV (List.nodup_cons.mp hN).1 hpre hk
    cases hs : step_eb P val m i with
    | done P' r => rw [hsd P' r hs]; rfl
    | cont P' v m' i' =>
      obtain ⟨hp, hlt, hmem⟩ := hc P' v m' i' hs
      obtain ⟨hV', hpre', hsh⟩ := hvc P' v m' i' hs
      by_cases hvk : v.1 ≤ k
      · rw [(hsc P' v m' i' hs).1 hvk]
        simp only [runR_eb]
        exact ih P' v m' i' hV' (nodup_next_eb hp hN) hpre' hvk
      · obtain ⟨r, hr⟩ := (hsc P' v m' i' hs).2 (by omega)
        rw [hr]
        simp only [runR_eb]
        exact runK_eb k f P' v m' i' (by omega)

/-- The result does not depend on the fuel, once there is enough. -/
theorem run_fuel_eb (B : ℕ) : ∀ (f f' : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ),
    (∀ e ∈ ents_eb P, e ≤ B) → val.1 ≤ B → B - val.1 < f → B - val.1 < f' →
    mixedInsertAux f P val m i = mixedInsertAux f' P val m i := by
  intro f
  induction f with
  | zero => intro f' P val m i _ _ h; omega
  | succ f ih =>
    intro f' P val m i hB hv hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      rw [mixedInsertAux_succ_eb, mixedInsertAux_succ_eb]
      obtain ⟨hd, hc⟩ := step_content_eb P val m i
      cases hs : step_eb P val m i with
      | done P' r => rfl
      | cont P' v m' i' =>
        obtain ⟨hp, hlt, hmem⟩ := hc P' v m' i' hs
        have hvB := hB _ hmem
        simp only [runR_eb]
        exact ih f' P' v m' i' (bound_next_eb hp hB hv) hvB (by omega) (by omega)

theorem fold_fuel_eb (B f f' : ℕ) (hf : B < f) (hf' : B < f') : ∀ (l : List ℕ) (P : STab),
    (∀ e ∈ ents_eb P, e ≤ B) → (∀ x ∈ l, x ≤ B) →
    l.foldl (insF_eb f) P = l.foldl (insF_eb f') P := by
  intro l
  induction l with
  | nil => intro P _ _; rfl
  | cons x l ih =>
    intro P hP hl
    simp only [List.foldl_cons]
    have hx := hl x (by simp)
    have e : insF_eb f P x = insF_eb f' P x := by
      unfold insF_eb
      rw [run_fuel_eb B f f' P (x, false) .row 0 hP hx (by simp only; omega) (by simp only; omega)]
    rw [e]
    have h1 := run_content_eb B f' P (x, false) .row 0 hP hx (by simp only; omega)
    apply ih
    · intro e he
      have := h1.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hP e h
      · rw [h]; exact hx
    · intro y hy; exact hl y (by simp [hy])

theorem fold_sim_eb (k B f : ℕ) (hf : B < f) : ∀ (l : List ℕ) (P : STab),
    Valid_eb P → (l ++ ents_eb P).Nodup → (∀ e ∈ ents_eb P, e ≤ B) → (∀ x ∈ l, x ≤ B) →
    Valid_eb (l.foldl (insF_eb f) P) ∧
    R_eb k (l.foldl (insF_eb f) P) =
      (l.filter fun x => decide (x ≤ k)).foldl (insF_eb f) (R_eb k P) := by
  intro l
  induction l with
  | nil => intro P hV _ _ _; exact ⟨hV, rfl⟩
  | cons x l ih =>
    intro P hV hN hP hl
    simp only [List.foldl_cons]
    have hx := hl x (by simp)
    have hN' : (x :: ents_eb P).Nodup := by
      have := hN.sublist (show (x :: ents_eb P).Sublist (x :: l ++ ents_eb P) by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.sublist_append_right _ _))
      exact this
    have h1 := run_content_eb B f P (x, false) .row 0 hP hx (by simp only; omega)
    have hV1 := (run_valid_eb B f P (x, false) .row 0 hV hN' (Or.inl rfl) hP hx
      (by simp only; omega)).1
    have hB1 : ∀ e ∈ ents_eb (insF_eb f P x), e ≤ B := by
      intro e he
      have := h1.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hP e h
      · rw [h]; exact hx
    have hN1 : (l ++ ents_eb (insF_eb f P x)).Nodup := by
      have hperm : (l ++ ents_eb (insF_eb f P x)).Perm (x :: l ++ ents_eb P) := by
        have := h1.append_left l
        refine this.trans ?_
        rw [List.perm_iff_count]; intro a
        simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append]
        omega
      exact hperm.nodup_iff.mpr hN
    obtain ⟨hVl, hRl⟩ := ih (insF_eb f P x) hV1 hN1 hB1 (fun y hy => hl y (by simp [hy]))
    refine ⟨hVl, ?_⟩
    rw [hRl]
    by_cases hxk : x ≤ k
    · rw [List.filter_cons, if_pos (by simpa using hxk), List.foldl_cons]
      congr 1
      exact run_sim_eb k f P (x, false) .row 0 hV hN' (Or.inl rfl) hxk
    · rw [List.filter_cons, if_neg (by simpa using hxk)]
      congr 1
      exact runK_eb k f P (x, false) .row 0 (by simp only; omega)

/-! ### Standardization of the subword of letters `≤ k` -/

theorem map_getD_range_eb (l : List ℕ) : (List.range l.length).map (fun j => l.getD j 0) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- Positions of the letters `≤ k`. -/
def idx_eb (k : ℕ) (u : List ℕ) : List ℕ :=
  (List.range u.length).filter fun j => decide (u.getD j 0 ≤ k)

theorem filter_eq_idx_eb (k : ℕ) (u : List ℕ) :
    u.filter (fun x => decide (x ≤ k)) = (idx_eb k u).map (fun j => u.getD j 0) := by
  conv_lhs => rw [← map_getD_range_eb u]
  rw [List.filter_map]; rfl

theorem idx_mem_eb (k : ℕ) (u : List ℕ) (a : ℕ) (ha : a < (idx_eb k u).length) :
    (idx_eb k u).getD a 0 < u.length ∧ u.getD ((idx_eb k u).getD a 0) 0 ≤ k := by
  have := getD_mem_eb (idx_eb k u) 0 a ha
  simpa [idx_eb] using this

theorem idx_mono_eb (k : ℕ) (u : List ℕ) (a b : ℕ) (hab : a < b) (hb : b < (idx_eb k u).length) :
    (idx_eb k u).getD a 0 < (idx_eb k u).getD b 0 := by
  have hs : (idx_eb k u).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb]
  exact List.pairwise_iff_getElem.mp hs a b (by omega) hb hab

theorem idx_surj_eb (k : ℕ) (u : List ℕ) (j : ℕ) (hj : j < u.length) (hk : u.getD j 0 ≤ k) :
    ∃ a, a < (idx_eb k u).length ∧ (idx_eb k u).getD a 0 = j := by
  have hm : j ∈ idx_eb k u :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hk⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨a, ha, List.getD_eq_getElem _ _ ha⟩

theorem filter_getD_eb (k : ℕ) (u : List ℕ) (a : ℕ) (ha : a < (idx_eb k u).length) :
    (u.filter (fun x => decide (x ≤ k))).getD a 0 = u.getD ((idx_eb k u).getD a 0) 0 := by
  rw [filter_eq_idx_eb]
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha]
  simp

theorem filter_length_eb (k : ℕ) (u : List ℕ) :
    (u.filter (fun x => decide (x ≤ k))).length = (idx_eb k u).length := by
  rw [filter_eq_idx_eb]; simp

/-- The label of a letter `≤ k` in `st(u)` is its label in `st(u_{≤ k})`. -/
theorem st_filter_getD_eb (k : ℕ) (u : List ℕ) (a : ℕ) (ha : a < (idx_eb k u).length) :
    (standardize (u.filter (fun x => decide (x ≤ k)))).getD a 0 =
      (standardize u).getD ((idx_eb k u).getD a 0) 0 := by
  have hJ := idx_mem_eb k u
  have hlen := filter_length_eb k u
  rw [PhiElem.st_getD _ a (by omega), PhiElem.st_getD u _ (hJ a ha).1]
  congr 1
  apply Finset.card_bij (fun b _ => (idx_eb k u).getD b 0)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    obtain ⟨hbl, hcond⟩ := hb
    rw [hlen] at hbl
    rw [filter_getD_eb k u b hbl, filter_getD_eb k u a ha] at hcond
    refine ⟨(hJ b hbl).1, ?_⟩
    rcases hcond with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, idx_mono_eb k u b a h2 ha⟩
  · intro b hb b' hb' hbb
    simp only [Finset.mem_filter, Finset.mem_range] at hb hb'
    rw [hlen] at hb hb'
    rcases Nat.lt_trichotomy b b' with h | h | h
    · have := idx_mono_eb k u b b' h hb'.1; omega
    · exact h
    · have := idx_mono_eb k u b' b h hb.1; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjl, hcond⟩ := hj
    have hjk : u.getD j 0 ≤ k := by have := (hJ a ha).2; omega
    obtain ⟨b, hb, rfl⟩ := idx_surj_eb k u j hjl hjk
    refine ⟨b, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [hlen, filter_getD_eb k u b hb, filter_getD_eb k u a ha]
    refine ⟨hb, ?_⟩
    rcases hcond with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      by_contra hc
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with h | h
      · rw [h] at h2; omega
      · have := idx_mono_eb k u a b h hb; omega

/-- A label is `≤ #{letters ≤ k}` iff its letter is `≤ k`. -/
theorem st_le_iff_eb (k : ℕ) (u : List ℕ) (j : ℕ) (hj : j < u.length) :
    (standardize u).getD j 0 ≤ (idx_eb k u).length ↔ u.getD j 0 ≤ k := by
  have hm : (idx_eb k u).length =
      ((Finset.range u.length).filter fun j' => u.getD j' 0 ≤ k).card := by
    unfold idx_eb; exact PhiElem.filter_range_length _ _
  rw [PhiElem.st_getD u j hj, hm]
  constructor
  · intro h
    by_contra hc
    have hsub : ((Finset.range u.length).filter fun j' => u.getD j' 0 ≤ k) ⊆
        ((Finset.range u.length).filter fun j' =>
          u.getD j' 0 < u.getD j 0 ∨ (u.getD j' 0 = u.getD j 0 ∧ j' < j)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1, Or.inl (by omega)⟩
    have := Finset.card_le_card hsub
    omega
  · intro h
    have hss : ((Finset.range u.length).filter fun j' =>
          u.getD j' 0 < u.getD j 0 ∨ (u.getD j' 0 = u.getD j 0 ∧ j' < j)) ⊂
        ((Finset.range u.length).filter fun j' => u.getD j' 0 ≤ k) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hj, h⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨hx.1, by omega⟩
    have := Finset.card_lt_card hss
    omega

theorem st_filter_eb (k : ℕ) (u : List ℕ) :
    standardize (u.filter (fun x => decide (x ≤ k))) =
      (idx_eb k u).map (fun j => (standardize u).getD j 0) := by
  apply List.ext_getElem (by rw [standardize_length_eb, filter_length_eb]; simp)
  intro a h1 h2
  have ha : a < (idx_eb k u).length := by simpa using h2
  rw [← List.getD_eq_getElem _ 0 h1, st_filter_getD_eb k u a ha]
  rw [List.getElem_map, List.getD_eq_getElem _ _ ha]

theorem st_filter'_eb (k : ℕ) (u : List ℕ) :
    (standardize u).filter (fun x => decide (x ≤ (idx_eb k u).length)) =
      standardize (u.filter (fun x => decide (x ≤ k))) := by
  rw [st_filter_eb]
  have hs := map_getD_range_eb (standardize u)
  rw [standardize_length_eb] at hs
  conv_lhs => rw [← hs]
  rw [List.filter_map]
  congr 1
  unfold idx_eb
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Function.comp]
  exact decide_eq_decide.mpr (st_le_iff_eb k u j hj)

/-- The letter attached to a label of `st(u_{≤ k})` is the same in `u` and in `u_{≤ k}`. -/
theorem letter_filter_eb (k : ℕ) (u : List ℕ) (e : ℕ)
    (he : e ∈ standardize (u.filter (fun x => decide (x ≤ k)))) :
    (u.filter (fun x => decide (x ≤ k))).getD
        ((standardize (u.filter (fun x => decide (x ≤ k)))).idxOf e) 0 =
      u.getD ((standardize u).idxOf e) 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
  have ha' : a < (idx_eb k u).length := by
    rw [standardize_length_eb, filter_length_eb] at ha; exact ha
  rw [(standardize_nodup_eb _).idxOf_getElem, filter_getD_eb k u a ha']
  have e1 : (standardize (u.filter (fun x => decide (x ≤ k))))[a] =
      (standardize u)[(idx_eb k u).getD a 0]'(by
        rw [standardize_length_eb]; exact (idx_mem_eb k u a ha').1) := by
    rw [← List.getD_eq_getElem _ 0 ha, st_filter_getD_eb k u a ha', List.getD_eq_getElem]
  rw [e1, (standardize_nodup_eb u).idxOf_getElem]

/-! ### Proof of `lem_trunc` -/

theorem mem_ents'_eb {P : STab} {row : List ML} {e : ML} (hr : row ∈ P) (he : e ∈ row) :
    e.1 ∈ ents_eb P := by
  simp only [ents_eb, List.mem_flatten, List.mem_map]
  exact ⟨_, ⟨row, hr, rfl⟩, List.mem_map_of_mem (f := fun x : ML => x.1) he⟩

theorem ents_mixedPQ_eb (v : List ℕ) :
    (ents_eb (mixedPQ (standardize v)).1).Perm (standardize v) := by
  have h := fold_content_eb (v.length + 1) (4 * (standardize v).length + 4)
    (by rw [standardize_length_eb]; omega) (standardize v) [] (by simp [ents_eb])
    (by intro x hx; have := standardize_le_eb v x hx; omega)
  rw [← mixedPQ_fst_eb] at h
  simpa [ents_eb] using h

theorem R_map_eb (k m : ℕ) (g : ML → ML) (X : STab)
    (h : ∀ row ∈ X, ∀ e ∈ row, ((g e).1 ≤ k ↔ e.1 ≤ m)) :
    R_eb k (X.map fun row => row.map g) = (R_eb m X).map fun row => row.map g := by
  have eA : (X.map fun row => row.map g).map (fk_eb k) =
      (X.map (fk_eb m)).map (fun row => row.map g) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp only [Function.comp, fk_eb, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    simp only [Function.comp]
    exact decide_eq_decide.mpr (h row hrow e he)
  unfold R_eb
  rw [eA, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Function.comp]

theorem valid_nil_eb : Valid_eb ([] : STab) := by
  constructor
  · intro r hr; simp at hr
  · intro r hr; simp at hr
  · intro r t ht; simp [ln_eb] at ht
  · intro r t ht; simp [ln_eb] at ht

theorem lem_trunc_b_eb (u : List ℕ) (k : ℕ) :
    Pmix (u.filter fun x => decide (x ≤ k)) = R_eb k (Pmix u) := by
  have hsl : (standardize u).length = u.length := standardize_length_eb u
  have hul : (u.filter fun x => decide (x ≤ k)).length ≤ u.length := List.length_filter_le _ _
  have h1 : R_eb k (Pmix u) = (R_eb (idx_eb k u).length (mixedPQ (standardize u)).1).map
      fun row => row.map fun e => (u.getD ((standardize u).idxOf e.1) 0, e.2) := by
    refine R_map_eb k (idx_eb k u).length
      (fun e => (u.getD ((standardize u).idxOf e.1) 0, e.2)) (mixedPQ (standardize u)).1 ?_
    intro row hrow e he
    have hmem : e.1 ∈ standardize u := (ents_mixedPQ_eb u).subset (mem_ents'_eb hrow he)
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
    simp only
    rw [← hje, (standardize_nodup_eb u).idxOf_getElem]
    have := st_le_iff_eb k u j (by omega)
    rw [List.getD_eq_getElem _ _ hj] at this
    exact this.symm
  have h2 : R_eb (idx_eb k u).length (mixedPQ (standardize u)).1 =
      (mixedPQ (standardize (u.filter fun x => decide (x ≤ k)))).1 := by
    rw [mixedPQ_fst_eb, mixedPQ_fst_eb]
    have hfs := (fold_sim_eb (idx_eb k u).length (u.length + 1) (4 * (standardize u).length + 4)
      (by omega) (standardize u) [] valid_nil_eb
      (by simpa [ents_eb] using standardize_nodup_eb u) (by simp [ents_eb])
      (fun x hx => by have := standardize_le_eb u x hx; omega)).2
    rw [hfs]
    have hR : R_eb (idx_eb k u).length ([] : STab) = [] := rfl
    rw [hR, st_filter'_eb k u]
    exact fold_fuel_eb ((u.filter fun x => decide (x ≤ k)).length + 1) _ _ (by omega)
      (by rw [standardize_length_eb]; omega) _ [] (by simp [ents_eb])
      (fun x hx => standardize_le_eb _ x hx)
  rw [h1, h2]
  unfold Pmix
  apply List.map_congr_left
  intro row hrow
  apply List.map_congr_left
  intro e he
  have hmem : e.1 ∈ standardize (u.filter fun x => decide (x ≤ k)) :=
    (ents_mixedPQ_eb _).subset (mem_ents'_eb hrow he)
  show ((u.filter fun x => decide (x ≤ k)).getD
      ((standardize (u.filter fun x => decide (x ≤ k))).idxOf e.1) 0, e.2) =
    (u.getD ((standardize u).idxOf e.1) 0, e.2)
  rw [letter_filter_eb k u e.1 hmem]

/-- **Lemma (lem:trunc).** (a) `P_mix(u)` has the letters of `u`; (b) `P_mix(u_{≤k})` is the
  subtableau of entries `≤ k`. -/
theorem lem_trunc (u : List ℕ) (k : ℕ) :
    (∀ x, wtL (absRows (Pmix u)) x = u.count x) ∧
      Pmix (u.filter fun x => decide (x ≤ k)) =
        ((Pmix u).map fun row => row.filter fun e => decide (e.1 ≤ k)).filter (· ≠ []) :=
  ⟨fun x => lem_trunc_a_eb u x, lem_trunc_b_eb u k⟩

theorem partialSum_succ_eb (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    partialSum l (i + 1) = partialSum l i + l.getD i 0 := by
  unfold partialSum
  rw [List.sum_take_succ _ _ hi, List.getD_eq_getElem _ _ hi]

theorem partialSum_le_eb (l : List ℕ) (i : ℕ) : ∀ d, i + d + 1 ≤ l.length →
    partialSum l i + l.getD i 0 ≤ partialSum l (i + d + 1) := by
  intro d
  induction d with
  | zero => intro h; rw [partialSum_succ_eb l i (by omega)]
  | succ d ih =>
    intro h
    have := ih (by omega)
    rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega, partialSum_succ_eb l (i + d + 1) (by omega)]
    omega

theorem decode_pos_eb : ∀ (l : List ℕ) (p : ℕ), p < l.sum →
    ∃ i s, i < l.length ∧ s < l.getD i 0 ∧ p = partialSum l i + s := by
  intro l
  induction l with
  | nil => intro p hp; simp at hp
  | cons a l ih =>
    intro p hp
    by_cases h : p < a
    · exact ⟨0, p, by simp, by simpa using h, by simp [partialSum]⟩
    · obtain ⟨i, s, hi, hs, hps⟩ := ih (p - a) (by simp at hp; omega)
      refine ⟨i + 1, s, by simpa using hi, by simpa using hs, ?_⟩
      simp only [partialSum, List.take_succ_cons, List.sum_cons] at hps ⊢
      omega

/-! ### `lem_Q`, Step 1: `P_RSK(w⁻¹) = U^o_μ` for `w` of class `C_1(μ)` -/

/-- Inverse of a permutation word of `[1..L]`. -/
def invPerm_eb (w : List ℕ) : List ℕ := (List.range w.length).map fun i => w.idxOf (i + 1) + 1

/-- Transpose of an ordinary tableau (list of rows). -/
def transpose_eb (X : OTab) : OTab :=
  (List.range (X.headD []).length).map fun j => X.filterMap (·[j]?)

/-- **Cited: Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13
  (1961), Lemma 7; Sagan, *The Symmetric Group*, 2nd ed., Thm. 3.2.3.** Reversing a word with
  distinct letters transposes its insertion tableau: `P_RSK(v^rev) = P_RSK(v)^t`. (Equivalent to
  the column-insertion statement of [Sag, §3.2] used in the note.) Checked by `#eval` on all
  permutations of length `≤ 6`. -/
theorem schensted_reverse_cited (v : List ℕ) (hv : v.Nodup) :
    Prsk v.reverse = transpose_eb (Prsk v) := by
  sorry

def rskF_eb (P : OTab) (x : ℕ) : OTab := (rskInsert P x).1

theorem rsk_foldl_fst_eb : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab),
    (l.foldl (fun (PQ : OTab × OTab) (xt : ℕ × ℕ) =>
      let r := rskInsert PQ.1 xt.1
      (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) PQ).1 = (l.map Prod.fst).foldl rskF_eb PQ.1 := by
  intro l
  induction l with
  | nil => intro PQ; rfl
  | cons a l ih => intro PQ; simp only [List.foldl_cons, List.map_cons]; rw [ih]; rfl

theorem Prsk_fold_eb (w : List ℕ) : Prsk w = w.foldl rskF_eb [] := by
  unfold Prsk rskPQ
  rw [rsk_foldl_fst_eb, List.zipIdx_map_fst]

/-- Row `r` of the tableau whose column `i` holds the `c i` largest elements of the block
  `I_i = {ps i + 1, …, ps (i+1)}`. -/
def rowT_eb (ps : ℕ → ℕ) (ℓ : ℕ) (c : ℕ → ℕ) (r : ℕ) : List ℕ :=
  ((List.range ℓ).filter fun i => decide (r < c i)).map fun i => ps (i + 1) - c i + r + 1

def tabT_eb (ps : ℕ → ℕ) (ℓ : ℕ) (c : ℕ → ℕ) (r n : ℕ) : OTab :=
  (List.range' r n).map (rowT_eb ps ℓ c)

theorem rowT_range_eb (ps : ℕ → ℕ) (ℓ : ℕ) (c : ℕ → ℕ) (hanti : ∀ i i', i ≤ i' → c i' ≤ c i)
    (r : ℕ) : ∃ a, rowT_eb ps ℓ c r = (List.range a).map (fun i => ps (i + 1) - c i + r + 1) ∧
      ∀ i, i < a ↔ (i < ℓ ∧ r < c i) := by
  have hpre := filter_range_prefix_eb (fun i => decide (r < c i))
    (by intro i i' hi h; simp only [decide_eq_true_eq] at h ⊢; have := hanti i' i hi; omega) ℓ
  refine ⟨((List.range ℓ).filter fun i => decide (r < c i)).length, by unfold rowT_eb; rw [← hpre],
    fun i => ?_⟩
  rw [← List.mem_range, ← hpre]
  simp

theorem tabT_succ_eb (ps : ℕ → ℕ) (ℓ : ℕ) (c : ℕ → ℕ) (r n : ℕ) :
    tabT_eb ps ℓ c r (n + 1) = rowT_eb ps ℓ c r :: tabT_eb ps ℓ c (r + 1) n := by
  simp [tabT_eb, List.range'_succ]

/-- One row insertion into `T(c)`: the next element of block `j` enters column `j`. -/
theorem rsk_ins_eb (ps : ℕ → ℕ) (ℓ : ℕ) (c : ℕ → ℕ) (j : ℕ)
    (hanti : ∀ i i', i ≤ i' → c i' ≤ c i) (hj : j < ℓ) (hstrict : ∀ i, i < j → c j < c i)
    (hμ : ∀ i, ps i + c i ≤ ps (i + 1)) (hcj : ps j + c j + 1 ≤ ps (j + 1)) :
    ∀ n r, r + n = c j →
      (rskInsert (tabT_eb ps ℓ c r (c 0 - r)) (ps (j + 1) - c j + r)).1 =
        tabT_eb ps ℓ (Function.update c j (c j + 1)) r
          (Function.update c j (c j + 1) 0 - r) := by
  have hpsmono : ∀ d i, ps i ≤ ps (i + d) := by
    intro d
    induction d with
    | zero => intro i; exact le_refl _
    | succ d ih => intro i; have := ih i; have := hμ (i + d); rw [← add_assoc]; omega
  have hc'anti : ∀ i i', i ≤ i' →
      Function.update c j (c j + 1) i' ≤ Function.update c j (c j + 1) i := by
    intro i i' hii
    by_cases h1 : i' = j
    · subst h1
      by_cases h2 : i = i'
      · subst h2; exact le_refl _
      · rw [Function.update_self, Function.update_of_ne h2]
        have := hstrict i (by omega); omega
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = j
      · subst h2; rw [Function.update_self]; have := hanti i i' hii; omega
      · rw [Function.update_of_ne h2]; exact hanti i i' hii
  -- rows below the insertion row are unchanged
  have hrow_same : ∀ r, c j < r →
      rowT_eb ps ℓ (Function.update c j (c j + 1)) r = rowT_eb ps ℓ c r := by
    intro r hr
    unfold rowT_eb
    have hf : (List.range ℓ).filter (fun i => decide (r < Function.update c j (c j + 1) i)) =
        (List.range ℓ).filter (fun i => decide (r < c i)) := by
      apply List.filter_congr
      intro i _
      by_cases h : i = j
      · subst h; rw [Function.update_self]
        simp only [decide_eq_decide]; omega
      · rw [Function.update_of_ne h]
    rw [hf]
    apply List.map_congr_left
    intro i hi
    have hi' : r < c i := by simpa using (List.mem_filter.mp hi).2
    have : i ≠ j := by rintro rfl; omega
    rw [Function.update_of_ne this]
  have htab_same : ∀ n r, c j < r →
      tabT_eb ps ℓ (Function.update c j (c j + 1)) r n = tabT_eb ps ℓ c r n := by
    intro n r hr
    unfold tabT_eb
    apply List.map_congr_left
    intro r' hr'
    exact hrow_same r' (by have := (List.mem_range'_1.mp hr').1; omega)
  intro n
  induction n with
  | zero =>
    intro r hr
    simp only [add_zero] at hr
    subst hr
    obtain ⟨a, hrow, ha⟩ := rowT_range_eb ps ℓ c hanti (c j)
    obtain ⟨a', hrow', ha'⟩ := rowT_range_eb ps ℓ _ hc'anti (c j)
    have haj : a = j := by
      apply le_antisymm
      · by_contra hcon
        have := (ha j).mp (by omega); omega
      · by_contra hcon
        have := (ha a).mpr ⟨by omega, hstrict a (by omega)⟩; omega
    have ha'j : a' = j + 1 := by
      apply le_antisymm
      · by_contra hcon
        have h1 := (ha' (j + 1)).mp (by omega)
        rw [Function.update_of_ne (by omega)] at h1
        have := hanti j (j + 1) (by omega); omega
      · by_contra hcon
        have := (ha' j).mpr ⟨hj, by rw [Function.update_self]; omega⟩; omega
    have hnew : rowT_eb ps ℓ c (c j) ++ [ps (j + 1) - c j + c j] =
        rowT_eb ps ℓ (Function.update c j (c j + 1)) (c j) := by
      rw [hrow, hrow', haj, ha'j, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro i hi
        rw [Function.update_of_ne (by have := List.mem_range.mp hi; omega)]
      · rw [Function.update_self]; congr 1; omega
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [Nat.sub_self, Function.update_self, show c 0 + 1 - c 0 = 1 by omega]
      simp only [tabT_eb, List.range'_zero, List.map_nil, List.range'_one, List.map_cons,
        rskInsert]
      rw [← hnew, hrow, haj]; simp
    · have h0 := hstrict 0 hj0
      rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ j),
        show c 0 - c j = (c 0 - c j - 1) + 1 by omega, tabT_succ_eb, tabT_succ_eb,
        htab_same _ _ (by omega)]
      have hnone : (rowT_eb ps ℓ c (c j)).findIdx? (fun y => decide (ps (j + 1) - c j + c j < y)) =
          none := by
        rw [List.findIdx?_eq_none_iff, hrow]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have h1 := (ha i).mp hi
        have h2 := hμ i
        have h3 := hpsmono (j - (i + 1)) (i + 1)
        rw [show i + 1 + (j - (i + 1)) = j by omega] at h3
        simp only [decide_eq_false_iff_not, not_lt]; omega
      simp only [rskInsert, hnone]
      rw [hnew]
  | succ n ih =>
    intro r hr
    have hrc : r < c j := by omega
    have h0 : c j ≤ c 0 := hanti 0 j (Nat.zero_le _)
    have hc'0 : c 0 ≤ Function.update c j (c j + 1) 0 := by
      by_cases h : (0 : ℕ) = j
      · subst h; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h]
    obtain ⟨a, hrow, ha⟩ := rowT_range_eb ps ℓ c hanti r
    obtain ⟨a', hrow', ha'⟩ := rowT_range_eb ps ℓ _ hc'anti r
    have haa : a' = a := by
      apply le_antisymm
      · by_contra hcon
        have h1 := (ha' a).mp (by omega)
        by_cases h : a = j
        · have := (ha j).mpr ⟨hj, hrc⟩; omega
        · rw [Function.update_of_ne h] at h1
          have := (ha a).mpr h1; omega
      · by_contra hcon
        have h1 := (ha a').mp (by omega)
        have : a' < a' := (ha' a').mpr ⟨h1.1, by
          by_cases h : a' = j
          · rw [h, Function.update_self]; omega
          · rw [Function.update_of_ne h]; exact h1.2⟩
        omega
    have hja : j < a := (ha j).mpr ⟨hj, hrc⟩
    have hsome : (rowT_eb ps ℓ c r).findIdx? (fun y => decide (ps (j + 1) - c j + r < y)) =
        some j := by
      rw [List.findIdx?_eq_some_iff_getElem, hrow]
      refine ⟨by simpa using hja, ?_, ?_⟩
      · simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]; omega
      · intro i hi
        simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, not_lt]
        have h1 := (ha i).mp (by omega)
        have h2 := hμ i
        have h3 := hpsmono (j - (i + 1)) (i + 1)
        rw [show i + 1 + (j - (i + 1)) = j by omega] at h3
        omega
    have hbump : (rowT_eb ps ℓ c r).getD j 0 = ps (j + 1) - c j + (r + 1) := by
      rw [hrow, List.getD_eq_getElem _ _ (by simpa using hja)]
      simp only [List.getElem_map, List.getElem_range]; omega
    have hset : (rowT_eb ps ℓ c r).set j (ps (j + 1) - c j + r) =
        rowT_eb ps ℓ (Function.update c j (c j + 1)) r := by
      rw [hrow, hrow', haa]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases h : j = i
      · subst h; rw [if_pos rfl, Function.update_self]; omega
      · rw [if_neg h, Function.update_of_ne (Ne.symm h)]
    rw [show c 0 - r = (c 0 - r - 1) + 1 by omega,
      show Function.update c j (c j + 1) 0 - r =
        (Function.update c j (c j + 1) 0 - (r + 1)) + 1 by omega,
      tabT_succ_eb, tabT_succ_eb]
    simp only [rskInsert, hsome]
    rw [hbump, hset, show c 0 - r - 1 = c 0 - (r + 1) by omega, ih (r + 1) (by omega)]

theorem filterMap_range_eb (g : ℕ → ℕ) : ∀ (N m : ℕ), m ≤ N →
    (List.range N).filterMap (fun r => if r < m then some (g r) else none) =
      (List.range m).map g := by
  intro N
  induction N with
  | zero => intro m hm; have : m = 0 := by omega
            subst this; simp
  | succ N ih =>
    intro m hm
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_or_ge N m with h | h
    · have hmN : m = N + 1 := by omega
      subst hmN
      have e1 : (List.range N).filterMap (fun r => if r < N + 1 then some (g r) else none) =
          (List.range N).filterMap (fun r => if r < N then some (g r) else none) := by
        apply List.filterMap_congr
        intro r hr
        have := List.mem_range.mp hr
        rw [if_pos (by omega), if_pos this]
      rw [e1, ih N (le_refl _), List.range_succ, List.map_append]
      simp
    · rw [ih m h]; simp [show ¬ N < m by omega]

/-- The transpose of `T(μ)` is the row-superstandard tableau. -/
theorem transpose_tabT_eb (l : List ℕ) (hstr : l.Pairwise (· > ·)) (hpos : ∀ p ∈ l, 0 < p) :
    transpose_eb (tabT_eb (partialSum l) l.length (fun i => l.getD i 0) 0 (l.getD 0 0)) =
      superstandard l := by
  have hanti : ∀ i i', i ≤ i' → l.getD i' 0 ≤ l.getD i 0 := by
    intro i i' hii
    rcases Nat.lt_or_ge i' l.length with h | h
    · rcases Nat.eq_or_lt_of_le hii with h2 | h2
      · subst h2; exact le_refl _
      · have := List.pairwise_iff_getElem.mp hstr i i' (by omega) h h2
        rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by omega)]; omega
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  have hrow : ∀ r, ∃ a, rowT_eb (partialSum l) l.length (fun i => l.getD i 0) r =
      (List.range a).map (fun i => partialSum l (i + 1) - l.getD i 0 + r + 1) ∧
      ∀ i, i < a ↔ (i < l.length ∧ r < l.getD i 0) :=
    fun r => rowT_range_eb (partialSum l) l.length (fun i => l.getD i 0) hanti r
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [transpose_eb, tabT_eb, superstandard]
  have hl0 : 0 < l.getD 0 0 := by
    rw [List.getD_eq_getElem _ _ h0]; exact hpos _ (List.getElem_mem h0)
  have hX : tabT_eb (partialSum l) l.length (fun i => l.getD i 0) 0 (l.getD 0 0) =
      (List.range (l.getD 0 0)).map (rowT_eb (partialSum l) l.length (fun i => l.getD i 0)) := by
    unfold tabT_eb; rw [List.range_eq_range']
  have hhead : ((tabT_eb (partialSum l) l.length (fun i => l.getD i 0) 0 (l.getD 0 0)).headD
      []).length = l.length := by
    rw [show l.getD 0 0 = (l.getD 0 0 - 1) + 1 by omega, tabT_succ_eb]
    simp only [List.headD_cons]
    obtain ⟨a, hr, ha⟩ := hrow 0
    rw [hr, List.length_map, List.length_range]
    apply le_antisymm
    · by_contra hcon; have := (ha l.length).mp (by omega); omega
    · by_contra hcon
      have : a < a := (ha a).mpr ⟨by omega, by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hpos _ (List.getElem_mem _)⟩
      omega
  unfold transpose_eb superstandard
  rw [hhead]
  apply List.map_congr_left
  intro j hj
  have hjl := List.mem_range.mp hj
  rw [hX, List.filterMap_map]
  have e1 : (List.range (l.getD 0 0)).filterMap
      ((fun x : List ℕ => x[j]?) ∘ rowT_eb (partialSum l) l.length (fun i => l.getD i 0)) =
      (List.range (l.getD 0 0)).filterMap (fun r => if r < l.getD j 0 then
        some (partialSum l j + r + 1) else none) := by
    apply List.filterMap_congr
    intro r _
    obtain ⟨a, hr, ha⟩ := hrow r
    simp only [Function.comp, hr, List.getElem?_map, List.getElem?_range]
    have hps := partialSum_succ_eb l j hjl
    by_cases h : r < l.getD j 0
    · have hja : j < a := (ha j).mpr ⟨hjl, h⟩
      rw [if_pos h, List.getElem?_range hja]
      simp only [Option.map_some, Option.some.injEq]; omega
    · have hja : ¬ j < a := fun hc => h ((ha j).mp hc).2
      rw [if_neg h, List.getElem?_eq_none (by simpa using hja)]; rfl
  rw [e1, filterMap_range_eb (fun r => partialSum l j + r + 1) _ _ (hanti 0 j (Nat.zero_le _))]

/-- **`lem_Q`, Step 1.** `P_RSK(w⁻¹) = U^o_μ` for `w` of class `C_1(μ)`. -/
theorem Prsk_inv_C1_eb (l : List ℕ) (hstr : l.Pairwise (· > ·)) (hpos : ∀ p ∈ l, 0 < p)
    (w : List ℕ) (hw : w.Perm (List.range' 1 l.sum)) (hC : IsC1 l w) :
    Prsk (invPerm_eb w) = superstandard l := by
  obtain ⟨hlen, hinc, hcross⟩ := hC
  have hnd : w.Nodup := hw.nodup_iff.mpr (List.nodup_range' ..)
  have hmem : ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ l.sum := by
    intro x; rw [hw.mem_iff, List.mem_range'_1]; omega
  have hinj : ∀ a b, a < w.length → b < w.length → w.getD a 0 = w.getD b 0 → a = b := by
    intro a b ha hb hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
    simpa using this
  have hl0 : ∀ i, l.length ≤ i → l.getD i 0 = 0 := by
    intro i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  have hlt : ∀ i, i + 1 < l.length → l.getD (i + 1) 0 < l.getD i 0 := by
    intro i hi
    have := List.pairwise_iff_getElem.mp hstr i (i + 1) (by omega) hi (by omega)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; omega
  have hps : ∀ i, i < l.length → partialSum l (i + 1) = partialSum l i + l.getD i 0 :=
    partialSum_succ_eb l
  have hpsge : ∀ i, l.length ≤ i → partialSum l i = l.sum := by
    intro i hi; unfold partialSum; rw [List.take_of_length_le hi]
  have hpsle : ∀ i, i < l.length → partialSum l i + l.getD i 0 ≤ l.sum := by
    intro i hi
    have := partialSum_le_eb l i (l.length - i - 1) (by omega)
    rw [show i + (l.length - i - 1) + 1 = l.length by omega, hpsge _ (le_refl _)] at this
    exact this
  have hposn : ∀ i t, i < l.length → t < l.getD i 0 → partialSum l i + t < w.length := by
    intro i t hi ht; rw [hlen]; have := hpsle i hi; omega
  have hval : ∀ i t, i < l.length → t < l.getD i 0 →
      1 ≤ w.getD (partialSum l i + t) 0 ∧ w.getD (partialSum l i + t) 0 ≤ l.sum :=
    fun i t hi ht => (hmem _).mp (getD_mem_eb w 0 _ (hposn i t hi ht))
  have hchain : ∀ i, i < l.length → ∀ d t, t + d + 1 < l.getD i 0 →
      w.getD (partialSum l i + t) 0 < w.getD (partialSum l i + t + d + 1) 0 := by
    intro i hi d
    induction d with
    | zero => intro t ht; exact hinc i hi t (by omega)
    | succ d ih =>
      intro t ht
      have h1 := ih t (by omega)
      have h2 := hinc i hi (t + d + 1) (by omega)
      rw [show partialSum l i + (t + d + 1) = partialSum l i + t + d + 1 by omega] at h2
      rw [show partialSum l i + t + (d + 1) + 1 = partialSum l i + t + d + 1 + 1 by omega]
      omega
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ → ℕ, ∀ x i, dd x i = ((List.range (l.getD i 0)).filter
      fun t => decide (t < l.getD i 0 ∧ w.getD (partialSum l i + t) 0 ≤ x)).length :=
    ⟨_, fun _ _ => rfl⟩
  have hB : ∀ x i, i < l.length → ∀ t,
      t < dd x i ↔ (t < l.getD i 0 ∧ w.getD (partialSum l i + t) 0 ≤ x) := by
    intro x i hi t
    have hpre := filter_range_prefix_eb
      (fun t => decide (t < l.getD i 0 ∧ w.getD (partialSum l i + t) 0 ≤ x)) (by
        intro r r' hr h
        simp only [decide_eq_true_eq] at h ⊢
        refine ⟨by omega, ?_⟩
        rcases Nat.eq_or_lt_of_le hr with h2 | h2
        · subst h2; exact h.2
        · have := hchain i hi (r - r' - 1) r' (by omega)
          rw [show partialSum l i + r' + (r - r' - 1) + 1 = partialSum l i + r by omega] at this
          omega) (l.getD i 0)
    rw [hdd, ← List.mem_range, ← hpre]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hdle : ∀ x i, dd x i ≤ l.getD i 0 := by
    intro x i; rw [hdd]
    exact (List.length_filter_le _ _).trans (by simp)
  have hd0 : ∀ x i, l.length ≤ i → dd x i = 0 := by
    intro x i hi; have := hdle x i; rw [hl0 i hi] at this; omega
  have hstep : ∀ x i, l.getD (i + 1) 0 - dd x (i + 1) ≤ l.getD i 0 - dd x i := by
    intro x i
    rcases Nat.lt_or_ge (i + 1) l.length with hi | hi
    · rcases Nat.lt_or_ge (dd x (i + 1)) (l.getD (i + 1) 0) with h1 | h1
      · have hc := hcross i hi (dd x (i + 1) + 1) (by omega) (by omega)
        have hl := hlt i hi
        rw [show partialSum l (i + 1) + (dd x (i + 1) + 1) - 1 =
            partialSum l (i + 1) + dd x (i + 1) by omega,
          show partialSum l i + (dd x (i + 1) + 1) + l.getD i 0 - l.getD (i + 1) 0 - 1 =
            partialSum l i + (dd x (i + 1) + (l.getD i 0 - l.getD (i + 1) 0)) by omega] at hc
        have n1 : x < w.getD (partialSum l (i + 1) + dd x (i + 1)) 0 := by
          by_contra hcon
          have := (hB x (i + 1) hi (dd x (i + 1))).mpr ⟨h1, by omega⟩
          omega
        have n2 : ¬ (dd x (i + 1) + (l.getD i 0 - l.getD (i + 1) 0) < dd x i) := by
          rw [hB x i (by omega)]; intro h; omega
        omega
      · omega
    · rw [hl0 (i + 1) hi]; omega
  have hanti : ∀ x i i', i ≤ i' → l.getD i' 0 - dd x i' ≤ l.getD i 0 - dd x i := by
    intro x i i' h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact (hstep x (i + d)).trans (ih (by omega))
  have hfold : ∀ m, m ≤ l.sum →
      ((List.range m).map (fun s => w.idxOf (l.sum - s) + 1)).foldl rskF_eb [] =
        tabT_eb (partialSum l) l.length (fun i => l.getD i 0 - dd (l.sum - m) i) 0
          (l.getD 0 0 - dd (l.sum - m) 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hall : l.getD 0 0 - dd l.sum 0 = 0 := by
        rcases Nat.lt_or_ge 0 l.length with hi | hi
        · have : ¬ (dd l.sum 0 < l.getD 0 0) := by
            intro hc
            have := (hB l.sum 0 hi (dd l.sum 0)).mpr ⟨hc, (hval 0 _ hi hc).2⟩
            omega
          omega
        · rw [hl0 0 hi]; omega
      simp only [Nat.sub_zero, List.range_zero, List.map_nil, List.foldl_nil]
      rw [hall]; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      obtain ⟨x, hx⟩ : ∃ x, x = l.sum - m := ⟨_, rfl⟩
      rw [← hx, show l.sum - (m + 1) = x - 1 by omega]
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      have hq : w.idxOf x < w.length := List.idxOf_lt_length_iff.mpr hxw
      have hwq : w.getD (w.idxOf x) 0 = x := by
        rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_idxOf hq
      obtain ⟨j, t0, hj, ht0, hqd⟩ := decode_pos_eb l (w.idxOf x) (by rw [← hlen]; exact hq)
      rw [hqd] at hwq
      have hdj : dd x j = t0 + 1 := by
        have h1 := (hB x j hj t0).mpr ⟨ht0, by omega⟩
        have h2 : ¬ (t0 + 1 < dd x j) := by
          rw [hB x j hj]; intro h
          have := hchain j hj 0 t0 (by omega)
          simp only [add_zero] at this
          rw [show partialSum l j + (t0 + 1) = partialSum l j + t0 + 1 by omega] at h
          omega
        omega
      have hdj' : dd (x - 1) j = t0 := by
        have h1 : ¬ (t0 < dd (x - 1) j) := by rw [hB (x - 1) j hj]; intro h; omega
        have h2 : t0 ≤ dd (x - 1) j := by
          rcases Nat.eq_zero_or_pos t0 with h0 | h0
          · omega
          · have h3 := hchain j hj 0 (t0 - 1) (by omega)
            rw [show partialSum l j + (t0 - 1) + 0 + 1 = partialSum l j + t0 by omega] at h3
            have := (hB (x - 1) j hj (t0 - 1)).mpr ⟨by omega, by omega⟩
            omega
        omega
      have hdi : ∀ i, i ≠ j → dd (x - 1) i = dd x i := by
        intro i hij
        rcases Nat.lt_or_ge i l.length with hi | hi
        · rw [hdd, hdd]; congr 1
          apply List.filter_congr
          intro t ht
          have htl := List.mem_range.mp ht
          have hne : w.getD (partialSum l i + t) 0 ≠ x := by
            intro he
            have := hinj (partialSum l i + t) (partialSum l j + t0) (hposn i t hi htl)
              (hposn j t0 hj ht0) (by rw [he, hwq])
            rcases Nat.lt_or_gt_of_ne hij with h | h
            · have := partialSum_le_eb l i (j - i - 1) (by omega)
              rw [show i + (j - i - 1) + 1 = j by omega] at this; omega
            · have := partialSum_le_eb l j (i - j - 1) (by omega)
              rw [show j + (i - j - 1) + 1 = i by omega] at this; omega
          simp only [decide_eq_decide]; omega
        · rw [hd0 _ i hi, hd0 _ i hi]
      have hfun : (fun i => l.getD i 0 - dd (x - 1) i) =
          Function.update (fun i => l.getD i 0 - dd x i) j (l.getD j 0 - dd x j + 1) := by
        funext i
        by_cases h : i = j
        · subst h; rw [Function.update_self, hdj, hdj']; omega
        · rw [Function.update_of_ne h, hdi i h]
      have hins := rsk_ins_eb (partialSum l) l.length (fun i => l.getD i 0 - dd x i) j
        (hanti x) hj ?_ ?_ ?_ (l.getD j 0 - dd x j) 0 (by simp)
      · simp only [Nat.sub_zero, add_zero] at hins
        unfold rskF_eb
        rw [hqd, show partialSum l j + t0 + 1 =
          partialSum l (j + 1) - (l.getD j 0 - dd x j) by rw [hps j hj, hdj]; omega, hins,
          ← hfun]
      · intro i hi
        have hj1 : j - 1 + 1 = j := by omega
        have hc := hcross (j - 1) (by omega) (t0 + 1) (by omega) (by rw [hj1]; omega)
        rw [hj1] at hc
        have hl := hlt (j - 1) (by omega)
        rw [hj1] at hl
        rw [show partialSum l j + (t0 + 1) - 1 = partialSum l j + t0 by omega,
          show partialSum l (j - 1) + (t0 + 1) + l.getD (j - 1) 0 - l.getD j 0 - 1 =
            partialSum l (j - 1) + (t0 + (l.getD (j - 1) 0 - l.getD j 0)) by omega] at hc
        have n2 : ¬ (t0 + (l.getD (j - 1) 0 - l.getD j 0) < dd x (j - 1)) := by
          rw [hB x (j - 1) (by omega)]; intro h; omega
        have h3 := hanti x i (j - 1) (by omega)
        rw [hdj]; omega
      · intro i
        rcases Nat.lt_or_ge i l.length with hi | hi
        · rw [hps i hi]; omega
        · rw [hpsge i hi, hpsge (i + 1) (by omega), hl0 i hi]; omega
      · rw [hps j hj, hdj]; omega
  have h0 : ∀ i, dd 0 i = 0 := by
    intro i
    rcases Nat.lt_or_ge i l.length with hi | hi
    · by_contra hne
      have h1 := (hB 0 i hi 0).mp (by omega)
      have := (hval i 0 hi h1.1).1
      simp only [add_zero] at h1 this
      omega
    · exact hd0 0 i hi
  have hrev : (invPerm_eb w).reverse =
      (List.range l.sum).map (fun s => w.idxOf (l.sum - s) + 1) := by
    unfold invPerm_eb; rw [hlen]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < l.sum := by simpa using h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    congr 2; omega
  have hndinv : (invPerm_eb w).Nodup := by
    unfold invPerm_eb
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    have hqa : w.idxOf (a + 1) < w.length := List.idxOf_lt_length_iff.mpr ((hmem _).mpr (by omega))
    have hqb : w.idxOf (b + 1) < w.length := List.idxOf_lt_length_iff.mpr ((hmem _).mpr (by omega))
    have e : w.idxOf (a + 1) = w.idxOf (b + 1) := by omega
    have ea : w.getD (w.idxOf (a + 1)) 0 = a + 1 := by
      rw [List.getD_eq_getElem _ _ hqa]; exact List.getElem_idxOf hqa
    have eb : w.getD (w.idxOf (b + 1)) 0 = b + 1 := by
      rw [List.getD_eq_getElem _ _ hqb]; exact List.getElem_idxOf hqb
    rw [e, eb] at ea; omega
  have hcite := schensted_reverse_cited (invPerm_eb w).reverse (List.nodup_reverse.mpr hndinv)
  rw [List.reverse_reverse] at hcite
  rw [hcite, Prsk_fold_eb, hrev, hfold l.sum (le_refl _)]
  simp only [Nat.sub_self, h0, Nat.sub_zero]
  exact transpose_tabT_eb l hstr hpos

/-! ### `lem_Q`, Step 3: the shifted rectification of `U^o_μ` is `U_μ` -/

/-- A labelled tableau whose row `r` holds the labels of `I_r` in the columns `col r t`. -/
def Spec_eb (l : List ℕ) (col : ℕ → ℕ → ℕ) (L : LTab) : Prop :=
  (L.map (·.1)).Nodup ∧ ∀ c lab, (c, lab) ∈ L ↔
    ∃ r t, r < l.length ∧ t < l.getD r 0 ∧ c = (r, col r t) ∧ lab = partialSum l r + t + 1

theorem Spec_congr_eb (l : List ℕ) (col col' : ℕ → ℕ → ℕ) (L : LTab)
    (h : ∀ r t, r < l.length → t < l.getD r 0 → col r t = col' r t) (hS : Spec_eb l col L) :
    Spec_eb l col' L := by
  refine ⟨hS.1, fun c lab => ?_⟩
  rw [hS.2]
  constructor
  · rintro ⟨r, t, hr, ht, hc, hl⟩; exact ⟨r, t, hr, ht, by rw [← h r t hr ht]; exact hc, hl⟩
  · rintro ⟨r, t, hr, ht, hc, hl⟩; exact ⟨r, t, hr, ht, by rw [h r t hr ht]; exact hc, hl⟩

theorem lk_some_eb : ∀ (L : LTab) (c : ℕ × ℕ) (lab : ℕ), (L.map (·.1)).Nodup → (c, lab) ∈ L →
    lk L c = some lab := by
  intro L
  induction L with
  | nil => intro c lab _ h; simp at h
  | cons e L ih =>
    intro c lab hnd hm
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold lk
    rw [List.find?_cons]
    by_cases he : e.1 = c
    · have : (e.1 == c) = true := by simpa using he
      rw [this]
      rcases List.mem_cons.mp hm with h | h
      · rw [← h]; rfl
      · exfalso; apply hnd.1; rw [he]
        exact List.mem_map_of_mem (f := fun x : (ℕ × ℕ) × ℕ => x.1) h
    · have : (e.1 == c) = false := by simpa using he
      rw [this]
      rcases List.mem_cons.mp hm with h | h
      · exfalso; apply he; rw [← h]
      · exact ih c lab hnd.2 h

theorem lk_none_eb (L : LTab) (c : ℕ × ℕ) (h : ∀ lab, (c, lab) ∉ L) : lk L c = none := by
  unfold lk
  have : L.find? (fun e => e.1 == c) = none := by
    rw [List.find?_eq_none]
    intro x hx hc
    have hxc : x.1 = c := by simpa using hc
    exact h x.2 (by rw [← hxc]; exact hx)
  rw [this]; rfl

theorem slide_right_eb (f : ℕ) (L : LTab) (i j a : ℕ) (h1 : lk L (i, j + 1) = some a)
    (h2 : (if i + 1 ≤ j then lk L (i + 1, j) else none) = none ∨
      ∃ b, (if i + 1 ≤ j then lk L (i + 1, j) else none) = some b ∧ a < b) :
    slide (f + 1) L (i, j) = slide f (((i, j), a) :: eraseCell L (i, j + 1)) (i, j + 1) := by
  rw [slide]
  rcases h2 with h2 | ⟨b, h2, hab⟩
  · simp only [h1, h2]
  · simp only [h1, h2, hab, if_true]

theorem slide_stop_eb (f : ℕ) (L : LTab) (i j : ℕ) (h1 : lk L (i, j + 1) = none)
    (h2 : (if i + 1 ≤ j then lk L (i + 1, j) else none) = none) :
    slide (f + 1) L (i, j) = L := by
  rw [slide]; simp only [h1, h2]

/-- Moving the label of the cell `(i, t0)` one step to the left into an empty cell. -/
theorem Spec_move_eb (l : List ℕ) (col : ℕ → ℕ → ℕ) (L : LTab) (hS : Spec_eb l col L)
    (i t0 j : ℕ) (hi : i < l.length) (ht0 : t0 < l.getD i 0) (hcol : col i t0 = j + 1)
    (hfree : ∀ r t, r < l.length → t < l.getD r 0 → (r, col r t) ≠ (i, j))
    (hinj : ∀ r t t', t < l.getD r 0 → t' < l.getD r 0 → col r t = col r t' → t = t') :
    Spec_eb l (fun r t => if r = i ∧ t = t0 then j else col r t)
      (((i, j), partialSum l i + t0 + 1) :: eraseCell L (i, j + 1)) := by
  have hmemE : ∀ c lab, (c, lab) ∈ eraseCell L (i, j + 1) ↔ ((c, lab) ∈ L ∧ c ≠ (i, j + 1)) := by
    intro c lab; unfold eraseCell; simp
  constructor
  · rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨⟨c, lab⟩, hx, hxc⟩ := List.mem_map.mp hm
      simp only at hxc
      subst hxc
      obtain ⟨r, t, hr, ht, hc, -⟩ := (hS.2 _ lab).mp ((hmemE _ lab).mp hx).1
      exact hfree r t hr ht hc.symm
    · exact hS.1.sublist ((List.filter_sublist).map _)
  · intro c lab
    rw [List.mem_cons, hmemE, hS.2]
    beta_reduce
    constructor
    · rintro (h | ⟨⟨r, t, hr, ht, hc, hl⟩, hne⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨i, t0, hi, ht0, by rw [if_pos ⟨rfl, rfl⟩], rfl⟩
      · refine ⟨r, t, hr, ht, ?_, hl⟩
        have : ¬ (r = i ∧ t = t0) := by
          rintro ⟨rfl, rfl⟩; exact hne (by rw [hc, hcol])
        rw [if_neg this]; exact hc
    · rintro ⟨r, t, hr, ht, hc, hl⟩
      by_cases h : r = i ∧ t = t0
      · obtain ⟨rfl, rfl⟩ := h
        left; rw [if_pos ⟨rfl, rfl⟩] at hc; rw [hc, hl]
      · right
        rw [if_neg h] at hc
        refine ⟨⟨r, t, hr, ht, hc, hl⟩, ?_⟩
        intro he
        rw [hc] at he
        obtain ⟨rfl, h2⟩ := Prod.mk.inj he
        exact h ⟨rfl, hinj r t t0 ht ht0 (by rw [h2, hcol])⟩

def colS_eb (st : ℕ → ℕ) (r t : ℕ) : ℕ := st r + t

def colK_eb (st : ℕ → ℕ) (i k : ℕ) (r t : ℕ) : ℕ :=
  if r = i then (if t < k then st i - 1 + t else st i + t) else st r + t

theorem slide_row_aux_eb (l : List ℕ) (st : ℕ → ℕ) (i : ℕ) (hi : i + 1 < l.length)
    (hlt : l.getD (i + 1) 0 < l.getD i 0) (hst1 : st (i + 1) = i + 1) (hc : i + 1 ≤ st i) :
    ∀ n k, k + n = l.getD i 0 → ∀ (L : LTab) (f : ℕ), n < f → Spec_eb l (colK_eb st i k) L →
      Spec_eb l (colK_eb st i (l.getD i 0)) (slide f L (i, st i - 1 + k)) := by
  intro n
  induction n with
  | zero =>
    intro k hk L f hf hS
    simp only [add_zero] at hk
    subst hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [slide_stop_eb]
    · exact hS
    · apply lk_none_eb
      intro lab hm
      obtain ⟨r, t, hr, ht, hcc, -⟩ := (hS.2 _ _).mp hm
      obtain ⟨h1, h2⟩ := Prod.mk.inj hcc
      subst h1
      simp only [colK_eb, if_true] at h2
      rw [if_pos ht] at h2
      omega
    · split_ifs with h
      · apply lk_none_eb
        intro lab hm
        obtain ⟨r, t, hr, ht, hcc, -⟩ := (hS.2 _ _).mp hm
        obtain ⟨h1, h2⟩ := Prod.mk.inj hcc
        subst h1
        simp only [colK_eb] at h2
        rw [if_neg (by omega)] at h2
        omega
      · rfl
  | succ n ih =>
    intro k hk L f hf hS
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ha : lk L (i, st i - 1 + k + 1) = some (partialSum l i + k + 1) :=
      lk_some_eb L _ _ hS.1 ((hS.2 _ _).mpr ⟨i, k, by omega, by omega, by
        simp only [colK_eb, if_true, lt_irrefl, if_false]
        congr 1; omega, rfl⟩)
    rw [slide_right_eb f' L i (st i - 1 + k) _ ha ?_]
    · have hmove := Spec_move_eb l (colK_eb st i k) L hS i k (st i - 1 + k) (by omega) (by omega)
        (by simp only [colK_eb, if_true, lt_irrefl, if_false]; omega)
        (by
          intro r t hr ht he
          obtain ⟨h1, h2⟩ := Prod.mk.inj he
          subst h1
          simp only [colK_eb, if_true] at h2
          split_ifs at h2 <;> omega)
        (by
          intro r t t' ht ht' he
          simp only [colK_eb] at he
          split_ifs at he <;> omega)
      have key := ih (k + 1) (by omega) _ f' (by omega)
        (Spec_congr_eb l _ (colK_eb st i (k + 1)) _ (by
          intro r t hr ht
          simp only [colK_eb]
          split_ifs <;> omega) hmove)
      rw [show st i - 1 + (k + 1) = st i - 1 + k + 1 by omega] at key
      exact key
    · by_cases h : i + 1 ≤ st i - 1 + k
      · rw [if_pos h]
        by_cases h2 : st i - 1 + k - (i + 1) < l.getD (i + 1) 0
        · right
          refine ⟨partialSum l (i + 1) + (st i - 1 + k - (i + 1)) + 1,
            lk_some_eb L _ _ hS.1 ((hS.2 _ _).mpr ⟨i + 1, st i - 1 + k - (i + 1), hi, h2, by
              simp only [colK_eb]
              rw [if_neg (by omega)]
              congr 1; omega, rfl⟩), ?_⟩
          rw [partialSum_succ_eb l i (by omega)]; omega
        · left
          apply lk_none_eb
          intro lab hm
          obtain ⟨r, t, hr, ht, hcc, -⟩ := (hS.2 _ _).mp hm
          obtain ⟨h1, h2'⟩ := Prod.mk.inj hcc
          subst h1
          simp only [colK_eb] at h2'
          rw [if_neg (by omega)] at h2'
          omega
      · left; rw [if_neg h]

/-- One slide into the cell left of row `i` moves row `i` one step to the left. -/
theorem slide_row_eb (l : List ℕ) (st : ℕ → ℕ) (i : ℕ) (hi : i + 1 < l.length)
    (hlt : l.getD (i + 1) 0 < l.getD i 0) (hst1 : st (i + 1) = i + 1) (hc : i + 1 ≤ st i)
    (L : LTab) (f : ℕ) (hf : l.getD i 0 < f) (hS : Spec_eb l (colS_eb st) L) :
    Spec_eb l (colS_eb (Function.update st i (st i - 1))) (slide f L (i, st i - 1)) := by
  have h0 : Spec_eb l (colK_eb st i 0) L := Spec_congr_eb l _ _ _ (by
    intro r t _ _
    simp only [colS_eb, colK_eb]
    by_cases h : r = i
    · subst h; rw [if_pos rfl, if_neg (Nat.not_lt_zero t)]
    · rw [if_neg h]) hS
  have := slide_row_aux_eb l st i hi hlt hst1 hc (l.getD i 0) 0 (by simp) L f hf h0
  simp only [add_zero] at this
  refine Spec_congr_eb l _ _ _ ?_ this
  intro r t hr ht
  simp only [colS_eb, colK_eb]
  by_cases h : r = i
  · subst h; rw [if_pos rfl, if_pos ht, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

/-- The inner cells left of row `i`, from right to left: `(i, i+n-1), …, (i, i)`. -/
def rowcells_eb (i n : ℕ) : List (ℕ × ℕ) := (List.range n).reverse.map fun m => (i, i + m)

theorem Spec_length_eb (l : List ℕ) (col : ℕ → ℕ → ℕ) (L : LTab) (hS : Spec_eb l col L)
    (i : ℕ) (hi : i < l.length) : l.getD i 0 ≤ L.length := by
  have hnd : ((List.range (l.getD i 0)).map
      fun t => ((i, col i t), partialSum l i + t + 1)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a _ b _ hab
    have := (Prod.mk.inj hab).2
    omega
  have hsub : ((List.range (l.getD i 0)).map
      fun t => ((i, col i t), partialSum l i + t + 1)) ⊆ L := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact (hS.2 _ _).mpr ⟨i, t, hi, List.mem_range.mp ht, rfl, rfl⟩
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

/-- Rectification along the cells left of row `i`. -/
theorem rect_row_eb (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length)
    (hlt : l.getD (i + 1) 0 < l.getD i 0) :
    ∀ (n : ℕ) (st : ℕ → ℕ) (L : LTab) (rest : List (ℕ × ℕ)) (f : ℕ), st i = i + n →
      st (i + 1) = i + 1 → Spec_eb l (colS_eb st) L → (∀ c ∈ rest, c.1 < i) → n ≤ f →
      ∃ (L' : LTab) (st' : ℕ → ℕ),
        rectify f L (rowcells_eb i n ++ rest) = rectify (f - n) L' rest ∧
        Spec_eb l (colS_eb st') L' ∧ st' i = i ∧ ∀ r, r ≠ i → st' r = st r := by
  intro n
  induction n with
  | zero =>
    intro st L rest f hst _ hS _ _
    exact ⟨L, st, by simp [rowcells_eb], hS, by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro st L rest f hst hst1 hS hrest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hcells : rowcells_eb i (n + 1) = (i, i + n) :: rowcells_eb i n := by
      simp [rowcells_eb, List.range_succ]
    have hnot1 : (i, i + n + 1) ∉ (i, i + n) :: (rowcells_eb i n ++ rest) := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · have := (Prod.mk.inj h).2; omega
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨m, hm', he⟩ := List.mem_map.mp h
          have := (Prod.mk.inj he).2
          have := List.mem_range.mp (List.mem_reverse.mp hm'); omega
        · have := hrest _ h; simp at this
    have hnot2 : (i + 1, i + n) ∉ (i, i + n) :: (rowcells_eb i n ++ rest) := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · have := (Prod.mk.inj h).1; omega
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨m, hm', he⟩ := List.mem_map.mp h
          have := (Prod.mk.inj he).1; omega
        · have := hrest _ h; simp at this
    have hfind : ((i, i + n) :: (rowcells_eb i n ++ rest)).find?
        (fun x => !(((i, i + n) :: (rowcells_eb i n ++ rest)).contains (x.1, x.2 + 1)) &&
          !(((i, i + n) :: (rowcells_eb i n ++ rest)).contains (x.1 + 1, x.2))) =
        some (i, i + n) := by
      apply List.find?_cons_of_pos
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨hnot1, hnot2⟩
    have hlen := Spec_length_eb l _ L hS i (by omega)
    have hS1 := slide_row_eb l st i hi hlt hst1 (by omega) L
      (2 * L.length + 2 * ((i, i + n) :: (rowcells_eb i n ++ rest)).length + 2) (by omega) hS
    rw [show st i - 1 = i + n by omega] at hS1
    obtain ⟨L', st', h1, h2, h3, h4⟩ := ih (Function.update st i (i + n)) _ rest f'
      (by rw [Function.update_self]) (by rw [Function.update_of_ne (by omega)]; exact hst1)
      hS1 hrest (by omega)
    refine ⟨L', st', ?_, h2, h3, fun r hr => by rw [h4 r hr, Function.update_of_ne hr]⟩
    rw [hcells, List.cons_append, rectify, hfind]
    simp only [List.erase_cons_head]
    rw [h1, show f' + 1 - (n + 1) = f' - n by omega]

theorem rectify_nil_eb (f : ℕ) (L : LTab) : rectify f L [] = L := by
  cases f <;> simp [rectify]

/-- Rectification along all inner cells, rows from the bottom up. -/
theorem rect_all_eb (l : List ℕ) (hlt : ∀ i, i + 1 < l.length → l.getD (i + 1) 0 < l.getD i 0) :
    ∀ (N : ℕ), N + 1 ≤ l.length → ∀ (st : ℕ → ℕ) (L : LTab) (f : ℕ),
      (∀ r, r < N → st r = l.length - 1) → (∀ r, N ≤ r → r < l.length → st r = r) →
      Spec_eb l (colS_eb st) L →
      ((List.range N).reverse.flatMap fun i => rowcells_eb i (l.length - 1 - i)).length ≤ f →
      Spec_eb l (colS_eb fun r => r)
        (rectify f L ((List.range N).reverse.flatMap fun i => rowcells_eb i (l.length - 1 - i))) := by
  intro N
  induction N with
  | zero =>
    intro _ st L f _ h2 hS _
    simp only [List.range_zero, List.reverse_nil, List.flatMap_nil, rectify_nil_eb]
    exact Spec_congr_eb l _ _ _ (fun r t hr _ => by simp only [colS_eb]; rw [h2 r (Nat.zero_le _) hr]) hS
  | succ N ih =>
    intro hN st L f h1 h2 hS hf
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons] at hf ⊢
    obtain ⟨L', st', e1, e2, e3, e4⟩ := rect_row_eb l N (by omega) (hlt N (by omega))
      (l.length - 1 - N) st L
      ((List.range N).reverse.flatMap fun i => rowcells_eb i (l.length - 1 - i)) f
      (by rw [h1 N (by omega)]; omega)
      (h2 (N + 1) (by omega) (by omega)) hS (by
        intro c hc
        obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc
        unfold rowcells_eb at hci
        obtain ⟨m, _, he⟩ := List.mem_map.mp hci
        have := List.mem_range.mp (List.mem_reverse.mp hi)
        rw [← he]; exact this)
      (by rw [List.length_append] at hf; simp only [rowcells_eb, List.length_map,
            List.length_reverse, List.length_range] at hf ⊢; omega)
    rw [e1]
    apply ih (by omega) st' L' _ ?_ ?_ e2
    · rw [List.length_append] at hf
      simp only [rowcells_eb, List.length_map, List.length_reverse, List.length_range] at hf ⊢
      omega
    · intro r hr; rw [e4 r (by omega)]; exact h1 r (by omega)
    · intro r hr hrl
      by_cases h : r = N
      · rw [h]; exact e3
      · rw [e4 r h]; exact h2 r (by omega) hrl

/-- `U^o` translated into the shifted plane: all rows start in column `ℓ - 1` (0-based). -/
def embed_eb (Y : OTab) : LTab :=
  (List.range Y.length).flatMap fun i =>
    ((Y.getD i []).zipIdx).map fun e => ((i, Y.length - 1 + e.2), e.1)

/-- The empty cells `(i, j)`, `i ≤ j ≤ ℓ - 2`: rows from the bottom up, each from right to left. -/
def inner_eb (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range (ℓ - 1)).reverse.flatMap fun i =>
    ((List.range (ℓ - 1)).reverse.filter fun j => decide (i ≤ j)).map fun j => (i, j)

/-- Shifted rectification of an ordinary tableau (rows that become empty are dropped). -/
def rect_eb (Y : OTab) : OTab :=
  (rowsOf (rectify ((inner_eb Y.length).length + 1) (embed_eb Y) (inner_eb Y.length))
    Y.length).filter (· ≠ [])

theorem filter_ge_eb (i s : ℕ) (h : i ≤ s) :
    (List.range s).filter (fun j => decide (i ≤ j)) = (List.range (s - i)).map (i + ·) := by
  conv_lhs => rw [show s = i + (s - i) by omega, List.range_add, List.filter_append]
  have e1 : (List.range i).filter (fun j => decide (i ≤ j)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; have := List.mem_range.mp ha; simp; omega
  have e2 : ((List.range (s - i)).map (i + ·)).filter (fun j => decide (i ≤ j)) =
      (List.range (s - i)).map (i + ·) := by
    rw [List.filter_eq_self]; intro a ha
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [e1, e2, List.nil_append]

theorem inner_rows_eb (ℓ : ℕ) :
    inner_eb ℓ = (List.range (ℓ - 1)).reverse.flatMap fun i => rowcells_eb i (ℓ - 1 - i) := by
  unfold inner_eb
  apply List.flatMap_congr
  intro i hi
  have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [List.filter_reverse, filter_ge_eb i (ℓ - 1) (by omega), ← List.map_reverse, List.map_map]
  rfl

theorem zipIdx_map_range_eb (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).zipIdx = (List.range m).map (fun t => (g t, t)) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

theorem superstandard_getD_eb (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (superstandard l).getD i [] =
      (List.range (l.getD i 0)).map fun t => partialSum l i + t + 1 := by
  simp [superstandard, List.getD_eq_getElem?_getD, hi]

theorem embed_spec_eb (l : List ℕ) :
    Spec_eb l (colS_eb fun _ => l.length - 1) (embed_eb (superstandard l)) := by
  have hlen : (superstandard l).length = l.length := by simp [superstandard]
  have hE : embed_eb (superstandard l) = (List.range l.length).flatMap fun i =>
      (List.range (l.getD i 0)).map fun t => ((i, l.length - 1 + t), partialSum l i + t + 1) := by
    unfold embed_eb
    rw [hlen]
    apply List.flatMap_congr
    intro i hi
    rw [superstandard_getD_eb l i (List.mem_range.mp hi), zipIdx_map_range_eb, List.map_map]
    rfl
  rw [hE]
  constructor
  · rw [List.map_flatMap, List.nodup_flatMap]
    constructor
    · intro i _
      rw [List.map_map]
      apply List.Nodup.map_on _ List.nodup_range
      intro a _ b _ hab
      have := (Prod.mk.inj hab).2
      omega
    · apply List.pairwise_lt_range.imp
      intro a b hab x hx hy
      beta_reduce at hx hy
      rw [List.map_map] at hx hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t', _, he⟩ := List.mem_map.mp hy
      have := (Prod.mk.inj he).1
      omega
  · intro c lab
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, colS_eb]
    constructor
    · rintro ⟨i, hi, t, ht, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨i, t, hi, ht, rfl, rfl⟩
    · rintro ⟨r, t, hr, ht, rfl, rfl⟩
      exact ⟨r, hr, t, ht, rfl⟩

theorem rowsOf_final_eb (l : List ℕ) (L : LTab) (hS : Spec_eb l (colS_eb fun r => r) L) :
    rowsOf L l.length = superstandard l := by
  unfold rowsOf superstandard
  apply List.map_congr_left
  intro i hi
  have hil := List.mem_range.mp hi
  have hLnd : L.Nodup := List.Nodup.of_map _ hS.1
  have hXnd : (L.filter fun e => decide (e.1.1 = i)).Nodup := hLnd.filter _
  have hEnd : ((List.range (l.getD i 0)).map
      fun t => ((i, i + t), partialSum l i + t + 1)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a _ b _ hab
    have := (Prod.mk.inj hab).2
    omega
  have hperm : (L.filter fun e => decide (e.1.1 = i)).Perm ((List.range (l.getD i 0)).map
      fun t => ((i, i + t), partialSum l i + t + 1)) := by
    rw [List.perm_ext_iff_of_nodup hXnd hEnd]
    rintro ⟨c, lab⟩
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_range]
    rw [hS.2]
    simp only [colS_eb]
    constructor
    · rintro ⟨⟨r, t, hr, ht, rfl, rfl⟩, h⟩
      simp only at h
      subst h
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨⟨i, t, hil, ht, rfl, rfl⟩, rfl⟩
  have hsort : ((L.filter fun e => decide (e.1.1 = i)).mergeSort
      (fun a b => decide (a.1.2 ≤ b.1.2))).Pairwise
      (fun a b => decide (a.1.2 ≤ b.1.2) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hEsort : ((List.range (l.getD i 0)).map
      fun t => ((i, i + t), partialSum l i + t + 1)).Pairwise
      (fun a b : (ℕ × ℕ) × ℕ => decide (a.1.2 ≤ b.1.2) = true) := by
    rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp
    intro a b hab
    simp only [decide_eq_true_eq]; omega
  have heq := List.Perm.eq_of_pairwise (le := fun a b : (ℕ × ℕ) × ℕ => decide (a.1.2 ≤ b.1.2) = true)
    (by
      intro a b ha hb h1 h2
      have ha' := hperm.subset ((List.mergeSort_perm _ _).subset ha)
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨t', _, rfl⟩ := List.mem_map.mp hb
      simp only [decide_eq_true_eq] at h1 h2
      have : t = t' := by omega
      rw [this]) hsort hEsort ((List.mergeSort_perm _ _).trans hperm)
  rw [heq, List.map_map]
  rfl

/-- **`lem_Q`, Step 3.** The shifted rectification of `U^o_μ` is `U_μ`. -/
theorem rect_superstandard_eb (l : List ℕ) (hstr : l.Pairwise (· > ·)) (hpos : ∀ p ∈ l, 0 < p) :
    rect_eb (superstandard l) = superstandard l := by
  have hlen : (superstandard l).length = l.length := by simp [superstandard]
  have hlt : ∀ i, i + 1 < l.length → l.getD (i + 1) 0 < l.getD i 0 := by
    intro i hi
    have := List.pairwise_iff_getElem.mp hstr i (i + 1) (by omega) hi (by omega)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; omega
  unfold rect_eb
  rw [hlen]
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [rowsOf, superstandard]
  have hS := rect_all_eb l hlt (l.length - 1) (by omega) (fun _ => l.length - 1)
    (embed_eb (superstandard l)) ((inner_eb l.length).length + 1) (fun _ _ => rfl)
    (fun r h1 h2 => by omega) (embed_spec_eb l) (by rw [← inner_rows_eb]; omega)
  rw [← inner_rows_eb] at hS
  rw [rowsOf_final_eb l _ hS, List.filter_eq_self]
  intro row hrow
  simp only [superstandard, List.mem_map, List.mem_range] at hrow
  obtain ⟨i, hi, rfl⟩ := hrow
  have : 0 < l.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
  simp only [ne_eq, decide_eq_true_eq, List.map_eq_nil_iff, List.range_eq_nil]
  omega

/-- **Cited: Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50 (1989),
  Thm. 6.10 with Cor. 6.3, Rem. 5.6 and Cor. 5.5.** For a permutation `w`, the Worley–Sagan
  insertion tableau of `w⁻¹` is `Q_mix(w)` (Thm. 6.10), and it is the shifted jeu de taquin
  rectification of `P_RSK(w⁻¹)` translated into the shifted plane (Cor. 6.3, Rem. 5.6); the
  rectification does not depend on the order of the slides (Cor. 5.5), so the particular order
  built into `rect_eb` may be used. Checked by `#eval` on all permutations of length `≤ 7`. -/
theorem haiman_Qmix_rectification_cited (w : List ℕ) (hw : w.Perm (List.range' 1 w.length)) :
    Qmix w = rect_eb (Prsk (invPerm_eb w)) := by
  sorry

/-- **Lemma (lem:Q).** For `w` of class `C_1(μ)`, `Q_mix(w) = U_μ`. Step 1 (`Prsk_inv_C1_eb`)
  and Step 3 (`rect_superstandard_eb`) of the note are proved here; Step 2 is Haiman's theorem
  `haiman_Qmix_rectification_cited`, and Step 1 uses `schensted_reverse_cited`. -/
theorem lem_Q (μ : SP) (w : List ℕ) (hw : w.Perm (List.range' 1 μ.size)) (hC : IsC1 μ.parts w) :
    Qmix w = superstandard μ.parts := by
  have hlen : w.length = μ.size := by simpa using hw.length_eq
  rw [haiman_Qmix_rectification_cited w (by rw [hlen]; exact hw),
    Prsk_inv_C1_eb μ.parts μ.strict μ.pos w hw hC, rect_superstandard_eb μ.parts μ.strict μ.pos]

/-! ### Shape of `P_mix` and standardization as a permutation (helpers for `lem_ground`) -/

theorem foldPQ_shape_eb (B f : ℕ) (hf : B < f) : ∀ (l : List (ℕ × ℕ)) (PQ : STab × OTab),
    Valid_eb PQ.1 → (l.map Prod.fst ++ ents_eb PQ.1).Nodup → (∀ e ∈ ents_eb PQ.1, e ≤ B) →
    (∀ x ∈ l, x.1 ≤ B) → shapeOf PQ.1 = shapeOf PQ.2 →
    shapeOf (l.foldl (fun (PQ : STab × OTab) (xt : ℕ × ℕ) =>
      let r := mixedInsertAux f PQ.1 (xt.1, false) .row 0
      (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) PQ).1 =
    shapeOf (l.foldl (fun (PQ : STab × OTab) (xt : ℕ × ℕ) =>
      let r := mixedInsertAux f PQ.1 (xt.1, false) .row 0
      (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) PQ).2 := by
  intro l
  induction l with
  | nil => intro PQ _ _ _ _ h; exact h
  | cons x l ih =>
    intro PQ hV hN hP hl hsh
    simp only [List.foldl_cons]
    have hx := hl x (by simp)
    have hN' : (x.1 :: ents_eb PQ.1).Nodup := by
      refine hN.sublist ?_
      simp only [List.map_cons, List.cons_append]
      exact List.Sublist.cons₂ _ (List.sublist_append_right _ _)
    have h1 := run_content_eb B f PQ.1 (x.1, false) .row 0 hP hx (by simp only; omega)
    obtain ⟨hV1, hs1⟩ := run_valid_eb B f PQ.1 (x.1, false) .row 0 hV hN' (Or.inl rfl) hP hx
      (by simp only; omega)
    apply ih
    · exact hV1
    · have hperm : (l.map Prod.fst ++ ents_eb (mixedInsertAux f PQ.1 (x.1, false) .row 0).1).Perm
          ((x :: l).map Prod.fst ++ ents_eb PQ.1) := by
        refine (h1.append_left _).trans ?_
        rw [List.perm_iff_count]; intro a
        simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append,
          List.map_cons]
        omega
      exact hperm.nodup_iff.mpr hN
    · intro e he
      have := h1.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hP e h
      · rw [h]; exact hx
    · intro y hy; exact hl y (by simp [hy])
    · simp only
      rw [hs1, shape_appendAt_gen_eb, hsh]

/-- `P_mix(u)` and `Q_mix(u)` have the same shape. -/
theorem shape_Pmix_eb (u : List ℕ) : shapeOf (Pmix u) = shapeOf (Qmix u) := by
  have e1 : shapeOf (Pmix u) = shapeOf (mixedPQ (standardize u)).1 := by
    simp [Pmix, shapeOf, Function.comp_def]
  rw [e1]
  unfold Qmix mixedPQ
  apply foldPQ_shape_eb (u.length + 1) _ (by rw [standardize_length_eb]; omega) _ ([], [])
    valid_nil_eb
  · rw [List.zipIdx_map_fst]; simpa [ents_eb] using standardize_nodup_eb u
  · simp [ents_eb]
  · intro x hx
    have : x.1 ∈ (standardize u).zipIdx.map Prod.fst := List.mem_map_of_mem hx
    rw [List.zipIdx_map_fst] at this
    have := standardize_le_eb u x.1 this; omega
  · rfl

theorem standardize_mem_eb (w : List ℕ) : ∀ x ∈ standardize w, 1 ≤ x ∧ x ≤ w.length := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [standardize_length_eb] at hk
  rw [← List.getD_eq_getElem _ 0 (by rw [standardize_length_eb]; exact hk), PhiElem.st_getD w k hk]
  have hss : ((Finset.range w.length).filter fun j =>
      w.getD j 0 < w.getD k 0 ∨ (w.getD j 0 = w.getD k 0 ∧ j < k)) ⊂ Finset.range w.length := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨k, Finset.mem_range.mpr hk, by simp⟩
  have := Finset.card_lt_card hss
  simp only [Finset.card_range] at this
  omega

theorem standardize_perm_eb (w : List ℕ) : (standardize w).Perm (List.range' 1 w.length) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (standardize_nodup_eb w) (List.nodup_range' ..)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset, List.mem_range'_1] at hx ⊢
    have := standardize_mem_eb w x hx; omega
  · rw [List.toFinset_card_of_nodup (List.nodup_range' ..),
      List.toFinset_card_of_nodup (standardize_nodup_eb w)]
    simp [standardize_length_eb]

theorem standardize_of_perm_eb (w : List ℕ) (hw : w.Perm (List.range' 1 w.length)) :
    standardize w = w := by
  have hnd : w.Nodup := hw.nodup_iff.mpr (List.nodup_range' ..)
  have hmem : ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ w.length := by
    intro x; rw [hw.mem_iff, List.mem_range'_1]; omega
  have hinj : ∀ a b, a < w.length → b < w.length → w.getD a 0 = w.getD b 0 → a = b := by
    intro a b ha hb hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
    simpa using this
  apply List.ext_getElem (standardize_length_eb w)
  intro k h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, PhiElem.st_getD w k h2, ← List.getD_eq_getElem _ 0 h2]
  have hk := (hmem _).mp (getD_mem_eb w 0 k h2)
  have hc : ((Finset.range w.length).filter fun j =>
      w.getD j 0 < w.getD k 0 ∨ (w.getD j 0 = w.getD k 0 ∧ j < k)).card =
      (Finset.Ico 1 (w.getD k 0)).card := by
    apply Finset.card_bij (fun j _ => w.getD j 0)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      have hj1 := (hmem _).mp (getD_mem_eb w 0 j hj.1)
      rcases hj.2 with h | ⟨h, h'⟩
      · omega
      · have := hinj j k hj.1 h2 h; omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      exact hinj a b ha.1 hb.1 hab
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hxw : x ∈ w := (hmem x).mpr (by omega)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxw
      refine ⟨j, ?_, List.getD_eq_getElem _ _ hj⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hj, Or.inl ?_⟩
      rw [List.getD_eq_getElem _ _ hj]; exact hx.2
  rw [hc, Nat.card_Ico]; omega

theorem shape_superstandard_eb (μ : List ℕ) : shapeOf (superstandard μ) = μ := by
  apply List.ext_getElem (by simp [shapeOf, superstandard])
  intro i h1 h2
  simp [shapeOf, superstandard, List.getD_eq_getElem?_getD, h2]

/-- If `st(u)` is of class `C_1(μ)`, then `P_mix(u)` has shape `μ` (via `lem_Q`). -/
theorem shape_of_C1_eb (μ : SP) (u : List ℕ) (hC : IsC1 μ.parts (standardize u)) :
    shapeOf (Pmix u) = μ.parts := by
  have hlen : (standardize u).length = μ.size := hC.1
  have hperm : (standardize u).Perm (List.range' 1 μ.size) := by
    have := standardize_perm_eb u
    rw [← standardize_length_eb u, hlen] at this; exact this
  have hQ := lem_Q μ (standardize u) hperm hC
  have hst : standardize (standardize u) = standardize u :=
    standardize_of_perm_eb _ (by rw [hlen]; exact hperm)
  rw [shape_Pmix_eb]
  have : Qmix u = Qmix (standardize u) := by unfold Qmix; rw [hst]
  rw [this, hQ, shape_superstandard_eb]

/-! ### Literature facts used for `thm_EBSOOT_phi` (cited, not formalized here) -/

/-- A hook word: strictly decreasing, then weakly increasing, `v_1 > ⋯ > v_a ≤ ⋯ ≤ v_L`
  (`a` is the 0-based position of the last letter of the decreasing part). -/
def IsHookWord_eb (v : List ℕ) : Prop :=
  ∃ a, (∀ i, i + 1 ≤ a → i + 1 < v.length → v.getD (i + 1) 0 < v.getD i 0) ∧
    (∀ i, a ≤ i → i + 1 < v.length → v.getD i 0 ≤ v.getD (i + 1) 0)

/-- **Cited: Serrano, *The shifted plactic monoid*, Math. Z. 266 (2010), Thm. 2.25** (see also
  Sagan, *Shifted tableaux, Schur Q-functions, and a conjecture of R. Stanley*, Thm. 4.2/Cor. 4.3
  for the standard case). The length of the first row of the mixed insertion tableau `P_mix(u)`
  is the maximal length of a hook subword `u_1 > ⋯ > u_a ≤ ⋯ ≤ u_L` of `u`. (Serrano states it
  for the standardization; strictly decreasing then weakly increasing subwords of `u` are the
  hook subwords of `st(u)`.) Checked by `#eval` on all words of length `≤ 6` over `{1,2,3}` and
  of length `≤ 5` over `{1,2,3,4}`. -/
theorem serrano_firstrow_hook_cited (u : List ℕ) :
    (∃ v, v.Sublist u ∧ IsHookWord_eb v ∧ v.length = ((Pmix u).getD 0 []).length) ∧
    ∀ v, v.Sublist u → IsHookWord_eb v → v.length ≤ ((Pmix u).getD 0 []).length := by
  sorry

/-- **Cited: Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50 (1989),
  Prop. 3.2 (with Def. 6.7); Serrano, Lemma 3.6.** Mixed insertion of a word, defined through
  standardization, gives a semistandard marked shifted tableau: `P_mix(u) ∈ MST_P(shape, n)`.
  Checked by `#eval` on the same words as `serrano_firstrow_hook_cited`. -/
theorem haiman_Pmix_semistandard_cited (n : ℕ) (hn : 0 < n) (u : List ℕ)
    (hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) (l : List ℕ) (hl : shapeOf (Pmix u) = l) :
    toFilling n hn l (Pmix u) ∈ SP.MSTPL n l := by
  sorry

/-! Injectivity of `u ↦ (P_mix(u), Q_mix(u))` (formerly cited as `haiman_mixed_injective_cited`)
  is proved below as `MixEv.mix_unique_ev` from the two finer citations. -/

/-- **Cited** — M. Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*,
  J. Combin. Theory Ser. A 50 (1989), Prop. 3.2; L. Serrano, *The shifted plactic monoid*,
  Math. Z. 266 (2010), Lemma 3.6. Mixed insertion commutes with standardization: the insertion
  tableau of `st(u)` is the standardization of `P_mix(u)` (equal unprimed letters numbered in
  reading order, equal primed letters in reverse reading order). The marks agree by the
  definition of `Pmix`; this is the statement on labels. The right-hand side is
  `stdRows (Pmix u)` (defined further down). -/
theorem haiman_prop3_2_std_cited (u : List ℕ) :
    absRows (mixedPQ (standardize u)).1 =
      rowsOf (stdMarked (cellsOf (Pmix u))) (Pmix u).length := by
  sorry

/-- **Cited** — Haiman, loc. cit., Remark 3.6 (see Def. 6.7 for shifted mixed insertion): mixed
  insertion is reversible, so a permutation is determined by its pair `(P_mix, Q_mix)`. -/
theorem haiman_rem3_6_injective_cited (L : ℕ) (w w' : List ℕ)
    (hw : w.Perm (List.range' 1 L)) (hw' : w'.Perm (List.range' 1 L))
    (h : mixedPQ w = mixedPQ w') : w = w' := by
  sorry

namespace MixEv

theorem pair_ext_ev {α β : Type*} : ∀ (l l' : List (α × β)),
    l.map (·.1) = l'.map (·.1) → l.map (·.2) = l'.map (·.2) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rw [pair_ext_ev l l' h1.2 h2.2, Prod.ext h1.1 h2.1]

theorem tab_ext_ev {α β : Type*} : ∀ (T T' : List (List (α × β))),
    T.map (fun r => r.map (·.1)) = T'.map (fun r => r.map (·.1)) →
    T.map (fun r => r.map (·.2)) = T'.map (fun r => r.map (·.2)) → T = T'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rw [tab_ext_ev l l' h1.2 h2.2, pair_ext_ev a b h1.1 h2.1]

theorem marks_Pmix_ev (u : List ℕ) :
    (Pmix u).map (fun r => r.map (·.2)) =
      (mixedPQ (standardize u)).1.map (fun r => r.map (·.2)) := by
  simp [Pmix, Function.comp_def]

theorem ents_Pmix_eq_ev (u : List ℕ) :
    ents_eb (Pmix u) = (ents_eb (mixedPQ (standardize u)).1).map
      (fun e => u.getD ((standardize u).idxOf e) 0) := by
  simp [ents_eb, Pmix, List.map_flatten, Function.comp_def]

/-- Uniqueness in Prop. (complement): a word is determined by `(P_mix, Q_mix)`. -/
theorem mix_unique_ev (u u' : List ℕ) (hP : Pmix u = Pmix u') (hQ : Qmix u = Qmix u') :
    u = u' := by
  have hlen : u.length = u'.length := by
    rw [← (ents_Pmix_eb u).length_eq, ← (ents_Pmix_eb u').length_eq, hP]
  have hP1 : (mixedPQ (standardize u)).1 = (mixedPQ (standardize u')).1 := by
    apply tab_ext_ev
    · have h1 := haiman_prop3_2_std_cited u
      have h2 := haiman_prop3_2_std_cited u'
      unfold absRows at h1 h2
      rw [h1, h2, hP]
    · rw [← marks_Pmix_ev u, ← marks_Pmix_ev u', hP]
  have hs : standardize u = standardize u' :=
    haiman_rem3_6_injective_cited u.length _ _ (standardize_perm_eb u)
      (by rw [hlen]; exact standardize_perm_eb u') (Prod.ext hP1 hQ)
  have h1 := ents_Pmix_eq_ev u
  have h2 := ents_Pmix_eq_ev u'
  rw [hP, h2, ← hs] at h1
  have hall := List.map_inj_left.mp h1
  rw [← map_idxOf_eb u, ← map_idxOf_eb u', ← hs]
  apply List.map_congr_left
  intro e he
  exact (hall e ((ents_mixedPQ_eb u).mem_iff.mpr he)).symm

end MixEv

/-! ### Proof of `thm_EBSOOT_phi` from the cited facts and `lem_Q` -/

theorem Qmix_of_C1_eb (μ : SP) (u : List ℕ) (hC : IsC1 μ.parts (standardize u)) :
    Qmix u = superstandard μ.parts := by
  have hlen : (standardize u).length = μ.size := hC.1
  have hperm : (standardize u).Perm (List.range' 1 μ.size) := by
    have := standardize_perm_eb u
    rw [← standardize_length_eb u, hlen] at this; exact this
  have hQ := lem_Q μ (standardize u) hperm hC
  have hst : standardize (standardize u) = standardize u :=
    standardize_of_perm_eb _ (by rw [hlen]; exact hperm)
  have : Qmix u = Qmix (standardize u) := by unfold Qmix; rw [hst]
  rw [this, hQ]

theorem arrayRows_shape_eb {la μ : SP}
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :
    shapeOf (arrayRows F) = μ.parts := by
  apply List.ext_getElem (by simp [shapeOf, arrayRows])
  intro i h1 h2
  simp [shapeOf, arrayRows]

theorem arrayRows_tab_eb {la μ : SP}
    {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len} (hF : IsBArray la μ F) :
    IsUnprimedTab la.len μ.parts (arrayRows F) := by
  refine ⟨arrayRows_shape_eb F, ?_, ?_, ?_⟩
  · intro row hrow x hx
    simp only [arrayRows, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    rw [List.mem_ofFn] at hx
    obtain ⟨t, rfl⟩ := hx
    have := (hF.fits ⟨i, t⟩).1
    simp only at this; omega
  · intro i t ht
    by_cases hi : i < μ.parts.length
    · rw [arrayRows_row F i hi] at ht
      simp only [List.length_ofFn] at ht
      rw [arrayRows_getD F i t hi (by omega), arrayRows_getD F i (t + 1) hi ht]
      have := hF.row_mono ⟨i, hi⟩ t ht
      rw [Fin.le_iff_val_le_val] at this; omega
    · rw [arrayRows_row_none F i (by omega)] at ht; simp at ht
  · intro i t ht ht'
    by_cases hi : i + 1 < μ.parts.length
    · rw [arrayRows_row F i (by omega)] at ht
      rw [arrayRows_row F (i + 1) hi] at ht'
      simp only [List.length_ofFn] at ht ht'
      rw [arrayRows_getD F i (t + 1) (by omega) ht, arrayRows_getD F (i + 1) t hi ht']
      have := hF.col_mono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (t + 1) t ht ht' rfl (by simp; omega)
      rw [Fin.le_iff_val_le_val] at this; omega
    · rw [arrayRows_row_none F (i + 1) (by omega)] at ht'; simp at ht'

/-- The letter of `w̄(S)` coming from the cell `(i, t)`. -/
theorem letter_F_eb {la μ : SP} (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (i t : ℕ) (hi : i < μ.parts.length) (ht : t < μ.parts.get ⟨i, hi⟩) :
    (revComp la.len (readingWord (arrayRows F))).getD
        (partialSum μ.parts i + (μ.parts.get ⟨i, hi⟩ - 1 - t)) 0 =
      la.len + 1 - (i + 1 + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val) := by
  have hp := part_eq_get' μ i hi
  have := PhiElem.letter la.len μ (arrayRows F) (arrayRows_shape_eb F) i
    (μ.parts.get ⟨i, hi⟩ - 1 - t) hi (by rw [hp]; omega)
  rw [this, hp, show μ.parts.get ⟨i, hi⟩ - 1 - (μ.parts.get ⟨i, hi⟩ - 1 - t) = t by omega,
    arrayRows_getD F i t hi ht]

/-- Two cells whose letters occur in this order in `w̄(S)` and with `S(c') ≤ S(c)`: the content
  strictly decreases. -/
theorem cells_order_eb {la μ : SP}
    {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len} (hF : IsBArray la μ F)
    (i i' t t' : ℕ) (hi : i < μ.parts.length) (hi' : i' < μ.parts.length)
    (ht : t < μ.parts.get ⟨i, hi⟩) (ht' : t' < μ.parts.get ⟨i', hi'⟩)
    (hpos : partialSum μ.parts i + (μ.parts.get ⟨i, hi⟩ - 1 - t) <
      partialSum μ.parts i' + (μ.parts.get ⟨i', hi'⟩ - 1 - t'))
    (hS : i' + 1 + (F ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩).val ≤ i + 1 + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val) :
    t' < t := by
  have g1 : μ.parts.getD i 0 = μ.parts.get ⟨i, hi⟩ := part_eq_get' μ i hi
  have g2 : μ.parts.getD i' 0 = μ.parts.get ⟨i', hi'⟩ := part_eq_get' μ i' hi'
  rcases Nat.lt_trichotomy i i' with h | h | h
  · by_contra hcon
    have hg := part_gap μ (k := i) (i := i') (by omega) hi'
    rw [part_eq_get' μ i hi, part_eq_get' μ i' hi'] at hg
    have hc : t' + (i' - i) < μ.parts.get ⟨i, hi⟩ := by omega
    have r1 := row_chain hF ⟨i, hi⟩ (t' + (i' - i) - t) t ht (by rw [show t + (t' + (i' - i) - t) = t' + (i' - i) by omega]; exact hc)
    have c1 := col_chain hF (i' - i) ⟨i, hi⟩ ⟨i', hi'⟩ (t' + (i' - i)) t' hc ht'
      (by simp; omega) (by simp; omega)
    simp only [show t + (t' + (i' - i) - t) = t' + (i' - i) by omega] at r1
    omega
  · subst h; omega
  · exfalso
    have := partialSum_le_eb μ.parts i' (i - i' - 1) (by omega)
    rw [show i' + (i - i' - 1) + 1 = i by omega, g2] at this
    omega

/-- Every hook subword of `w̄(S)` with letters `≤ k` has length `≤ λ_{n+1-k}`. -/
theorem hook_bound_eb {la μ : SP}
    {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len} (hF : IsBArray la μ F)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ la.len) (v : List ℕ)
    (hv : v.Sublist (revComp la.len (readingWord (arrayRows F))))
    (hvk : ∀ x ∈ v, x ≤ k) (hh : IsHookWord_eb v) : v.length ≤ la.part (la.len - k) := by
  rcases Nat.eq_zero_or_pos v.length with h0 | hL
  · omega
  have hulen : (revComp la.len (readingWord (arrayRows F))).length = μ.parts.sum := by
    have := (lem_inC1 la.len μ _ (arrayRows_tab_eb hF)).1
    rwa [standardize_length_eb] at this
  obtain ⟨is, hvis, hpw⟩ := List.sublist_eq_map_getElem hv
  have hLis : is.length = v.length := by rw [hvis]; simp
  obtain ⟨ps, hps⟩ : ∃ ps : List ℕ, ps = is.map Fin.val := ⟨_, rfl⟩
  have hpm : ∀ m (hm : m < v.length), ps.getD m 0 = (is[m]'(by omega)).val := by
    intro m hm
    rw [hps, List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have hp_lt : ∀ m, m < v.length → ps.getD m 0 < μ.parts.sum := by
    intro m hm
    rw [hpm m hm, ← hulen]; exact (is[m]'(by omega)).isLt
  have hp_v : ∀ m, m < v.length →
      v.getD m 0 = (revComp la.len (readingWord (arrayRows F))).getD (ps.getD m 0) 0 := by
    intro m hm
    rw [hpm m hm, List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ (is[m]'(by omega)).isLt]
    simp [hvis]
  have hp_mono : ∀ m, m + 1 < v.length → ps.getD m 0 < ps.getD (m + 1) 0 := by
    intro m hm
    rw [hpm m (by omega), hpm (m + 1) hm]
    exact List.pairwise_iff_getElem.mp hpw m (m + 1) (by omega) (by omega) (by omega)
  obtain ⟨a, hdec, hinc⟩ := hh
  obtain ⟨a0, ha0def⟩ : ∃ a0, a0 = min a (v.length - 1) := ⟨_, rfl⟩
  have ha0 : a0 < v.length := by omega
  have hdec0 : ∀ i, i + 1 ≤ a0 → v.getD (i + 1) 0 < v.getD i 0 :=
    fun i hi => hdec i (by omega) (by omega)
  have hinc0 : ∀ i, a0 ≤ i → i + 1 < v.length → v.getD i 0 ≤ v.getD (i + 1) 0 :=
    fun i hi hil => hinc i (by omega) hil
  have hchain : ∀ m, m ≤ a0 → v.getD m 0 + m ≤ v.getD 0 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      have := ih (by omega)
      have := hdec0 m (by omega)
      omega
  have hv0 : v.getD 0 0 ≤ k := hvk _ (getD_mem_eb v 0 0 hL)
  have hcell : ∀ m, m < v.length → ∃ (i t : ℕ) (hi : i < μ.parts.length)
      (ht : t < μ.parts.get ⟨i, hi⟩),
      ps.getD m 0 = partialSum μ.parts i + (μ.parts.get ⟨i, hi⟩ - 1 - t) := by
    intro m hm
    obtain ⟨i, s, hi, hs, hpsm⟩ := decode_pos_eb μ.parts (ps.getD m 0) (hp_lt m hm)
    have hs' : s < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact hs
    exact ⟨i, μ.parts.get ⟨i, hi⟩ - 1 - s, hi, by omega, by rw [hpsm]; congr 1; omega⟩
  have htail : ∀ d m, m + d + 1 = v.length → a0 ≤ m → ∃ (i t : ℕ) (hi : i < μ.parts.length)
      (ht : t < μ.parts.get ⟨i, hi⟩),
      ps.getD m 0 = partialSum μ.parts i + (μ.parts.get ⟨i, hi⟩ - 1 - t) ∧ d ≤ t := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      obtain ⟨i, t, hi, ht, hp⟩ := hcell m (by omega)
      exact ⟨i, t, hi, ht, hp, Nat.zero_le _⟩
    | succ d ih =>
      intro m hm ham
      obtain ⟨i', t', hi', ht', hp', hd⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨i, t, hi, ht, hp⟩ := hcell m (by omega)
      refine ⟨i, t, hi, ht, hp, ?_⟩
      have hlt := hp_mono m (by omega)
      rw [hp, hp'] at hlt
      have hle := hinc0 m ham (by omega)
      rw [hp_v m (by omega), hp_v (m + 1) (by omega), hp, hp', letter_F_eb F i t hi ht,
        letter_F_eb F i' t' hi' ht'] at hle
      have f1 := (hF.fits ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).1
      have f2 := (hF.fits ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩).1
      simp only at f1 f2
      have := cells_order_eb hF i i' t t' hi hi' ht ht' hlt (by omega)
      omega
  obtain ⟨i, t, hi, ht, hp, hd⟩ := htail (v.length - 1 - a0) a0 (by omega) (le_refl _)
  have hva := hp_v a0 ha0
  rw [hp, letter_F_eb F i t hi ht] at hva
  have hfit := hF.fits ⟨⟨i, hi⟩, ⟨t, ht⟩⟩
  simp only at hfit
  have hc := hchain a0 (le_refl _)
  have hg := part_gap la (k := la.len - k) (i := i + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val) (by omega)
    (by have := hfit.1; unfold SP.len at this; exact this)
  omega

theorem absv_toFilling_eb (n : ℕ) (hn : 0 < n) (l : List ℕ) (T : STab) (h1 : shapeOf T = l)
    (e1 : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) (i : Fin l.length) (t : Fin (l.get i)) :
    (toFilling n hn l T).absv ⟨i, t⟩ = ((T.getD i.val []).getD t.val (1, false)).1 := by
  have hl1 : T.length = l.length := by rw [← h1]; simp [shapeOf]
  have hi : i.val < T.length := by rw [hl1]; exact i.isLt
  have hr1 : T[i.val].length = l.get i := by
    have : (shapeOf T)[i.val]'(by simp [shapeOf]; exact hi) = l[i.val] := by simp [h1]
    simpa [shapeOf] using this
  have ht : t.val < T[i.val].length := by rw [hr1]; exact t.isLt
  simp only [Filling.absv, toFilling]
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ht]
  have b1 := e1 _ (List.getElem_mem hi) _ (List.getElem_mem ht)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem R_head_eb (k : ℕ) (T : STab) (h : fk_eb k (T.getD 0 []) ≠ []) :
    (R_eb k T).getD 0 [] = fk_eb k (T.getD 0 []) := by
  cases T with
  | nil => simp [fk_eb] at h
  | cons hd tl =>
    simp only [List.getD_cons_zero] at h ⊢
    simp [R_eb, List.filter_cons, h]

/-- **Theorem 23 (thm:EBSOOT)**, main part: `Φ(S)` has shape `μ`, lies in `SOOT(λ/μ)`, and `Φ`
  is injective on `E^B(λ/μ)`. -/
theorem thm_EBSOOT_phi (la μ : SP) (h : μ.Subset la) :
    (∀ F ∈ EB la μ, InSOOT la μ.parts (Phi F)) ∧ Set.InjOn (Phi (la := la) (μ := μ)) ↑(EB la μ) := by
  constructor
  · intro F hF
    have hB : IsBArray la μ F := by simpa [EB] using hF
    have hS := arrayRows_tab_eb hB
    have hC := lem_inC1 la.len μ _ hS
    have hshape : shapeOf (Phi F) = μ.parts := shape_of_C1_eb μ _ hC
    have hu : ∀ x ∈ revComp la.len (readingWord (arrayRows F)), 1 ≤ x ∧ x ≤ la.len := by
      intro x hx
      simp only [revComp, readingWord, List.mem_reverse, List.mem_map, List.mem_flatten] at hx
      obtain ⟨y, ⟨row, hrow, hy⟩, rfl⟩ := hx
      have := hS.2.1 row hrow y hy; omega
    have hent : ∀ row ∈ Phi F, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ la.len :=
      fun row hrow e he => hu _ ((ents_Pmix_eb _).subset (mem_ents'_eb hrow he))
    refine ⟨hshape, hent, fun hn => ?_⟩
    have hM : toFilling la.len hn μ.parts (Phi F) ∈ SP.MSTPL la.len μ.parts :=
      haiman_Pmix_semistandard_cited la.len hn _ hu μ.parts hshape
    by_cases hl0 : 0 < μ.parts.length
    · rw [lem_firstrow la μ.parts hl0 μ.strict]
      refine ⟨hM, fun j hj => ?_⟩
      have hM' : IsMSTP (toFilling la.len hn μ.parts (Phi F)) := by
        simpa [SP.MSTPL, MSTP] using hM
      have habs := absv_toFilling_eb la.len hn μ.parts (Phi F) hshape hent
      have hrowlen : ((Phi F).getD 0 []).length = μ.parts.get ⟨0, hl0⟩ := by
        have hl1 : (Phi F).length = μ.parts.length := by rw [← hshape]; simp [shapeOf]
        have : (shapeOf (Phi F))[0]'(by simp [shapeOf]; omega) = μ.parts[0] := by simp [hshape]
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa [shapeOf] using this
      -- the first row weakly increases in absolute value
      have hmono : ∀ d s (hs : s + d < μ.parts.get ⟨0, hl0⟩),
          (toFilling la.len hn μ.parts (Phi F)).absv
            ⟨⟨0, hl0⟩, ⟨s, Nat.lt_of_le_of_lt (Nat.le_add_right s d) hs⟩⟩ ≤
          (toFilling la.len hn μ.parts (Phi F)).absv ⟨⟨0, hl0⟩, ⟨s + d, hs⟩⟩ := by
        intro d
        induction d with
        | zero => intro s hs; exact le_refl _
        | succ d ih =>
          intro s hs
          exact (ih s (by omega)).trans
            (absv_le_of_cd_le _ _ _ (hM'.row_mono ⟨0, hl0⟩ (s + d) hs))
      obtain ⟨k, hkdef⟩ : ∃ k, k = (((Phi F).getD 0 []).getD j (1, false)).1 := ⟨_, rfl⟩
      have hkb : 1 ≤ k ∧ k ≤ la.len := by
        rw [hkdef]
        exact hent _ (getD_mem_eb _ [] 0 (by
          have : (Phi F).length = μ.parts.length := by rw [← hshape]; simp [shapeOf]
          omega)) _ (getD_mem_eb _ _ j (by rw [hrowlen]; exact hj))
      have hgoal : (toFilling la.len hn μ.parts (Phi F)).absv ⟨⟨0, hl0⟩, ⟨j, hj⟩⟩ = k := by
        rw [habs, hkdef]
      rw [hgoal]
      -- the first `j + 1` entries of row `0` are `≤ k`
      have hpre : ∀ s, s ≤ j → (((Phi F).getD 0 []).getD s (1, false)).1 ≤ k := by
        intro s hs
        have := hmono (j - s) s (by rw [show s + (j - s) = j by omega]; exact hj)
        simp only [show s + (j - s) = j by omega] at this
        rw [habs, habs] at this
        rw [hkdef]; exact this
      have hfk : j + 1 ≤ (fk_eb k ((Phi F).getD 0 [])).length := by
        have hsub : (((Phi F).getD 0 []).take (j + 1)).filter (fun e => decide (e.1 ≤ k)) =
            ((Phi F).getD 0 []).take (j + 1) := by
          rw [List.filter_eq_self]
          intro e he
          obtain ⟨s, hs1, hs2, rfl⟩ := mem_take_getD_eb (1, false) he
          simpa using hpre s (by omega)
        have := ((List.take_sublist (j + 1) ((Phi F).getD 0 [])).filter
          (fun e => decide (e.1 ≤ k))).length_le
        rw [hsub, List.length_take] at this
        unfold fk_eb
        have hj' : j + 1 ≤ ((Phi F).getD 0 []).length := by rw [hrowlen]; omega
        omega
      have hhead := R_head_eb k (Phi F) (by intro he; rw [he] at hfk; simp at hfk)
      have htr := (lem_trunc (revComp la.len (readingWord (arrayRows F))) k).2
      obtain ⟨v, hv1, hv2, hv3⟩ := (serrano_firstrow_hook_cited
        ((revComp la.len (readingWord (arrayRows F))).filter fun x => decide (x ≤ k))).1
      have hrow0 : ((Pmix ((revComp la.len (readingWord (arrayRows F))).filter
          fun x => decide (x ≤ k))).getD 0 []) = fk_eb k ((Phi F).getD 0 []) := by
        rw [htr]; exact hhead
      rw [hrow0] at hv3
      have hb := hook_bound_eb hB k hkb.1 hkb.2 v (hv1.trans List.filter_sublist)
        (fun x hx => by
          have := hv1.subset hx
          simpa using (List.mem_filter.mp this).2) hv2
      have := (lt_part_iff_le_f la j (la.len + 1 - k) (by omega) (by omega)).mp
        (by rw [show la.len + 1 - k - 1 = la.len - k by omega]; omega)
      omega
    · simp only [SP.SOOTL, SOOT, mem_filter]
      exact ⟨hM, fun u _ => absurd u.1.isLt (by omega)⟩
  · intro F1 hF1 F2 hF2 hEq
    have hB1 : IsBArray la μ F1 := by simpa [EB] using hF1
    have hB2 : IsBArray la μ F2 := by simpa [EB] using hF2
    have Q1 := Qmix_of_C1_eb μ _ (lem_inC1 la.len μ _ (arrayRows_tab_eb hB1))
    have Q2 := Qmix_of_C1_eb μ _ (lem_inC1 la.len μ _ (arrayRows_tab_eb hB2))
    have hu := MixEv.mix_unique_ev _ _ hEq (Q1.trans Q2.symm)
    funext c
    obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := c
    have l1 := letter_F_eb F1 i t hi ht
    have l2 := letter_F_eb F2 i t hi ht
    rw [hu, l2] at l1
    have f1 := (hB1.fits ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).1
    have f2 := (hB2.fits ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).1
    simp only at f1 f2
    apply Fin.ext
    omega

/-- Entries of a list tableau of shape `l` are recovered from its filling. -/
theorem toFilling_inj_eb (n : ℕ) (hn : 0 < n) (l : List ℕ) (T1 T2 : STab)
    (h1 : shapeOf T1 = l) (h2 : shapeOf T2 = l)
    (e1 : ∀ row ∈ T1, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) (e2 : ∀ row ∈ T2, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (h : toFilling n hn l T1 = toFilling n hn l T2) : T1 = T2 := by
  have hl1 : T1.length = l.length := by rw [← h1]; simp [shapeOf]
  have hl2 : T2.length = l.length := by rw [← h2]; simp [shapeOf]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hr1 : T1[i].length = l[i]'(by omega) := by
    have : (shapeOf T1)[i]'(by simp [shapeOf]; omega) = l[i]'(by omega) := by simp [h1]
    simpa [shapeOf] using this
  have hr2 : T2[i].length = l[i]'(by omega) := by
    have : (shapeOf T2)[i]'(by simp [shapeOf]; omega) = l[i]'(by omega) := by simp [h2]
    simpa [shapeOf] using this
  apply List.ext_getElem (by omega)
  intro t ht1 ht2
  have hc := congrFun h ⟨⟨i, by omega⟩, ⟨t, by simp only [List.get_eq_getElem]; omega⟩⟩
  simp only [toFilling, Prod.mk.injEq, Fin.mk.injEq] at hc
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2,
    List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hc
  have b1 := e1 _ (List.getElem_mem hi1) _ (List.getElem_mem ht1)
  have b2 := e2 _ (List.getElem_mem hi2) _ (List.getElem_mem ht2)
  obtain ⟨hc1, hc2⟩ := hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc1
  exact Prod.ext (by omega) hc2

/-- With no cells, the empty filling lies in `SOOT`. -/
theorem soot_card_pos_eb (la μ : SP) (h0 : μ.parts.length = 0) : 1 ≤ SP.sootCard la μ := by
  unfold SP.sootCard
  apply Finset.card_pos.mpr
  refine ⟨fun u => absurd u.1.isLt (by omega), ?_⟩
  simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and]
  exact ⟨⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
    fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
    fun i => absurd i.isLt (by omega)⟩, fun u _ => absurd u.1.isLt (by omega)⟩

/-- **Theorem 23**, counting part `|E^D| ≤ |E^B| ≤ |SOOT|`. -/
theorem thm_EBSOOT (la μ : SP) (h : μ.Subset la) :
    (ED la μ).card ≤ (EB la μ).card ∧ (EB la μ).card ≤ SP.sootCard la μ := by
  refine ⟨prop_EDEB la μ, ?_⟩
  obtain ⟨hmem, hinj⟩ := thm_EBSOOT_phi la μ h
  by_cases hn : 0 < la.len
  · unfold SP.sootCard
    apply Finset.card_le_card_of_injOn (fun F => toFilling la.len hn μ.parts (Phi F))
    · intro F hF
      exact (hmem F hF).2.2 hn
    · intro F1 hF1 F2 hF2 hEq
      obtain ⟨s1, b1, -⟩ := hmem F1 hF1
      obtain ⟨s2, b2, -⟩ := hmem F2 hF2
      exact hinj hF1 hF2 (toFilling_inj_eb la.len hn μ.parts _ _ s1 s2 b1 b2 hEq)
  · have h0 : μ.parts.length = 0 := by have := h.1; unfold SP.len at this hn; omega
    refine le_trans (Finset.card_le_one.mpr fun F1 _ F2 _ => ?_) (soot_card_pos_eb la μ h0)
    funext u
    exact absurd u.1.isLt (by omega)

/-! ## The cases of equality -/

/-- `wt(Φ(S))_k = wt(S)_{n+1-k}` for any list tableau `S` (from `lem_trunc` (a)). -/
theorem weight_PhiRows_eb (n : ℕ) (S : OTab) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    wtL (absRows (PhiRows n S)) k = wtL S (n + 1 - k) := by
  unfold PhiRows
  rw [(lem_trunc (revComp n (readingWord S)) 0).1 k]
  unfold revComp readingWord wtL
  rw [List.count_reverse, List.count_eq_countP, List.countP_map, ← List.sum_reverse,
    ← List.map_reverse, ← List.count_flatten, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  simp only [Function.comp, beq_iff_eq]
  constructor <;> intro hx <;> omega

/-- The absolute values of a list tableau, read off its filling. -/
theorem absRows_toFilling_eb (n : ℕ) (hn : 0 < n) (l : List ℕ) (T : STab) (h1 : shapeOf T = l)
    (e1 : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) :
    absRows T = List.ofFn fun i : Fin l.length => List.ofFn fun t : Fin (l.get i) =>
      (toFilling n hn l T).absv ⟨i, t⟩ := by
  have hl1 : T.length = l.length := by rw [← h1]; simp [shapeOf]
  apply List.ext_getElem (by simp [absRows, hl1])
  intro i hi1 hi2
  have hi : i < T.length := by simpa [absRows] using hi1
  have hr1 : T[i].length = l[i]'(by omega) := by
    have : (shapeOf T)[i]'(by simp [shapeOf]; omega) = l[i]'(by omega) := by simp [h1]
    simpa [shapeOf] using this
  simp only [absRows, List.getElem_map, List.getElem_ofFn]
  apply List.ext_getElem (by simp [hr1])
  intro t ht1 ht2
  have ht : t < T[i].length := by simpa using ht1
  simp only [List.getElem_map, List.getElem_ofFn, Filling.absv, toFilling]
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ht]
  have b1 := e1 _ (List.getElem_mem hi) _ (List.getElem_mem ht)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Number of cells of the filling with `|T| = k`. -/
theorem card_toFilling_eb (n : ℕ) (hn : 0 < n) (l : List ℕ) (T : STab) (h1 : shapeOf T = l)
    (e1 : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) (k : ℕ) :
    (univ.filter fun u : Cell l.length (fun i => l.get i) =>
      (toFilling n hn l T).absv u = k).card = wtL (absRows T) k := by
  rw [absRows_toFilling_eb n hn l T h1 e1, card_filter, Fintype.sum_sigma]
  simp only [wtL, List.map_ofFn, List.sum_ofFn, Function.comp, count_ofFn]

open Classical in
/-- **Lemma (lem:weightclass)**, second part, with the weight condition on `S` restricted to the
  letters `1..n` (the form used in `thm_strict`). -/
theorem weightclass_strict_eb (la μ : SP) (h : μ.Subset la)
    (ha : ∃ a : ℕ → ℕ,
      ((EB la μ).filter fun F => ∀ k, 1 ≤ k → k ≤ la.len → wtL (arrayRows F) k = a k).card <
      ((SP.SOOTL la μ.parts).filter fun (T : Filling la.len μ.parts.length
          (fun i => μ.parts.get i)) =>
        ∀ k, 1 ≤ k → k ≤ la.len →
          ((univ.filter fun u => T.absv u = k).card = a (la.len + 1 - k))).card) :
    (EB la μ).card < SP.sootCard la μ := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨hmem, hinj⟩ := thm_EBSOOT_phi la μ h
  by_cases hn : 0 < la.len
  swap
  · refine lt_of_le_of_lt (Finset.card_le_card ?_) (lt_of_lt_of_le ha (Finset.card_le_card ?_))
    · intro F hF
      simp only [Finset.mem_filter]
      exact ⟨hF, fun k hk1 hk2 => by omega⟩
    · intro T hT
      simp only [Finset.mem_filter] at hT
      exact hT.1
  by_contra hcon
  have hmaps : ∀ F ∈ EB la μ, toFilling la.len hn μ.parts (Phi F) ∈ SP.SOOTL la μ.parts := by
    intro F hF
    exact (hmem F hF).2.2 hn
  have hinj' : Set.InjOn (fun F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len =>
      toFilling la.len hn μ.parts (Phi F)) ↑(EB la μ) := by
    intro F1 hF1 F2 hF2 hEq
    obtain ⟨s1, b1, -⟩ := hmem F1 hF1
    obtain ⟨s2, b2, -⟩ := hmem F2 hF2
    exact hinj hF1 hF2 (toFilling_inj_eb la.len hn μ.parts _ _ s1 s2 b1 b2 hEq)
  have himg : (EB la μ).image (fun F => toFilling la.len hn μ.parts (Phi F)) =
      SP.SOOTL la μ.parts := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
      exact hmaps F hF
    · rw [Finset.card_image_of_injOn hinj']
      unfold SP.sootCard at hcon; omega
  have hsub : ((SP.SOOTL la μ.parts).filter fun (T : Filling la.len μ.parts.length
        (fun i => μ.parts.get i)) => ∀ k, 1 ≤ k → k ≤ la.len →
          ((univ.filter fun u => T.absv u = k).card = a (la.len + 1 - k))) ⊆
      ((EB la μ).filter fun F => ∀ k, 1 ≤ k → k ≤ la.len → wtL (arrayRows F) k = a k).image
        (fun F => toFilling la.len hn μ.parts (Phi F)) := by
    intro T hT
    simp only [Finset.mem_filter] at hT
    obtain ⟨hT1, hT2⟩ := hT
    rw [← himg] at hT1
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT1
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨F, ⟨hF, fun k hk1 hk2 => ?_⟩, rfl⟩
    obtain ⟨s1, b1, -⟩ := hmem F hF
    have h3 := hT2 (la.len + 1 - k) (by omega) (by omega)
    rw [card_toFilling_eb la.len hn μ.parts _ s1 b1] at h3
    have h4 := weight_PhiRows_eb la.len (arrayRows F) (la.len + 1 - k) (by omega) (by omega)
    rw [show la.len + 1 - (la.len + 1 - k) = k by omega] at h3 h4
    unfold Phi at h3
    omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

open Classical in
/-- **Lemma (lem:weightclass).** `wt(Φ(S))_k = wt(S)_{n+1-k}`; hence a strictly smaller weight
  class forces `|E^B| < |SOOT|`. Weights are vectors `(a_1, …, a_n)` as in the paper, so the
  condition on `S` is asked only for `1 ≤ k ≤ n` (for all `k` the statement fails at
  `λ = μ = (1)`). -/
theorem lem_weightclass (la μ : SP) (h : μ.Subset la) :
    (∀ F ∈ EB la μ, ∀ k, 1 ≤ k → k ≤ la.len →
      wtL (absRows (Phi F)) k = wtL (arrayRows F) (la.len + 1 - k)) ∧
    ((∃ a : ℕ → ℕ,
        ((EB la μ).filter fun F =>
          ∀ k, 1 ≤ k → k ≤ la.len → wtL (arrayRows F) k = a k).card <
        ((SP.SOOTL la μ.parts).filter fun (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) =>
          ∀ k, 1 ≤ k → k ≤ la.len →
            ((univ.filter fun u => T.absv u = k).card = a (la.len + 1 - k))).card) →
      (EB la μ).card < SP.sootCard la μ) :=
  ⟨fun F _ k hk1 hk2 => weight_PhiRows_eb la.len (arrayRows F) k hk1 hk2,
    weightclass_strict_eb la μ h⟩

/-- Rows `q, q+1, …` of the ground state, moved to the top left corner. -/
def groundFrom_eb (μ : List ℕ) (q : ℕ) : OTab :=
  (List.range (μ.length - q)).map fun j => List.replicate (μ.getD (q + j) 0) (q + j + 1)

theorem revComp_ground_eb (n : ℕ) (μ : List ℕ) :
    revComp n (readingWord (groundRows μ)) =
      ((List.range μ.length).map fun i => List.replicate (μ.getD i 0) (n + 1 - (i + 1))).flatten := by
  rw [PhiElem.revComp_eq]
  simp [groundRows, List.map_replicate, List.reverse_replicate, Function.comp_def]

theorem revComp_groundFrom_eb (n : ℕ) (μ : List ℕ) (q : ℕ) :
    revComp n (readingWord (groundFrom_eb μ q)) =
      ((List.range (μ.length - q)).map fun j =>
        List.replicate (μ.getD (q + j) 0) (n + 1 - (q + j + 1))).flatten := by
  rw [PhiElem.revComp_eq]
  simp [groundFrom_eb, List.map_replicate, List.reverse_replicate, Function.comp_def]

theorem filter_ground_eb (n : ℕ) (μ : List ℕ) (q : ℕ) (hq : q < μ.length) (hn : μ.length ≤ n) :
    (revComp n (readingWord (groundRows μ))).filter (fun x => decide (x ≤ n + 1 - (q + 1))) =
      revComp n (readingWord (groundFrom_eb μ q)) := by
  rw [revComp_ground_eb, revComp_groundFrom_eb]
  conv_lhs => rw [show μ.length = q + (μ.length - q) by omega, List.range_add]
  rw [List.map_append, List.flatten_append, List.filter_append]
  have e1 : (((List.range q).map fun i =>
      List.replicate (μ.getD i 0) (n + 1 - (i + 1))).flatten).filter
        (fun x => decide (x ≤ n + 1 - (q + 1))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at ha
    obtain ⟨l, ⟨i, hi, rfl⟩, hal⟩ := ha
    have := (List.mem_replicate.mp hal).2
    simp only [decide_eq_true_eq]; omega
  have e2 : ((((List.range (μ.length - q)).map (q + ·)).map fun i =>
      List.replicate (μ.getD i 0) (n + 1 - (i + 1))).flatten).filter
        (fun x => decide (x ≤ n + 1 - (q + 1))) =
      (((List.range (μ.length - q)).map (q + ·)).map fun i =>
      List.replicate (μ.getD i 0) (n + 1 - (i + 1))).flatten := by
    rw [List.filter_eq_self]
    intro a ha
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at ha
    obtain ⟨l, ⟨i, ⟨j, hj, rfl⟩, rfl⟩, hal⟩ := ha
    have := (List.mem_replicate.mp hal).2
    simp only [decide_eq_true_eq]; omega
  rw [e1, e2, List.nil_append, List.map_map]
  rfl

theorem groundFrom_getD_eb (μ : List ℕ) (q i : ℕ) :
    (groundFrom_eb μ q).getD i [] =
      if i < μ.length - q then List.replicate (μ.getD (q + i) 0) (q + i + 1) else [] := by
  unfold groundFrom_eb
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem getD_replicate_eb (m a t : ℕ) (h : t < m) : (List.replicate m a).getD t 0 = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]

theorem groundFrom_tab_eb (n : ℕ) (μ : SP) (q : ℕ) (hq : q < μ.parts.length)
    (hn : μ.parts.length ≤ n) :
    IsUnprimedTab n (μ.parts.drop q) (groundFrom_eb μ.parts q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [shapeOf, groundFrom_eb])
    intro j h1 h2
    have hj : q + j < μ.parts.length := by simp at h2; omega
    simp [shapeOf, groundFrom_eb, List.getD_eq_getElem?_getD, hj]
  · intro row hrow x hx
    simp only [groundFrom_eb, List.mem_map, List.mem_range] at hrow
    obtain ⟨j, hj, rfl⟩ := hrow
    have := (List.mem_replicate.mp hx).2
    omega
  · intro i t ht
    rw [groundFrom_getD_eb] at ht ⊢
    split_ifs at ht ⊢ with h
    · simp only [List.length_replicate] at ht
      rw [getD_replicate_eb _ _ _ (by omega), getD_replicate_eb _ _ _ ht]
    · simp at ht
  · intro i t ht ht'
    rw [groundFrom_getD_eb] at ht ⊢
    rw [groundFrom_getD_eb] at ht' ⊢
    split_ifs at ht ht' ⊢ with h1 h2
    · simp only [List.length_replicate] at ht ht'
      rw [getD_replicate_eb _ _ _ ht, getD_replicate_eb _ _ _ ht']
      omega
    · simp at ht'
    · simp at ht
    · simp at ht

/-- **Lemma (lem:ground).** Cells of `T_0 = Φ(S_0)` with `|T_0| ≤ n+1-p` form the shifted diagram
  of `(μ_p, …, μ_ℓ)`; all entries are `≥ n+1-ℓ`. -/
theorem lem_ground (la μ : SP) (h : μ.Subset la) (p : ℕ) (hp : 1 ≤ p) (hpl : p ≤ μ.len) :
    shapeOf (((PhiRows la.len (groundRows μ.parts)).map fun row =>
        row.filter fun e => decide (e.1 ≤ la.len + 1 - p)).filter (· ≠ [])) =
      μ.parts.drop (p - 1) ∧
    ∀ row ∈ PhiRows la.len (groundRows μ.parts), ∀ e ∈ row, la.len + 1 - μ.len ≤ e.1 := by
  have hl : μ.parts.length ≤ la.len := h.1
  have hpl' : p ≤ μ.parts.length := hpl
  constructor
  · have hb := (lem_trunc (revComp la.len (readingWord (groundRows μ.parts)))
      (la.len + 1 - p)).2
    unfold PhiRows
    rw [← hb]
    have hf := filter_ground_eb la.len μ.parts (p - 1) (by omega) hl
    rw [show p - 1 + 1 = p by omega] at hf
    rw [hf]
    let μ' : SP := ⟨μ.parts.drop (p - 1), μ.strict.sublist (List.drop_sublist _ _),
      fun x hx => μ.pos x (List.mem_of_mem_drop hx)⟩
    exact shape_of_C1_eb μ' _ (lem_inC1 la.len μ' _
      (groundFrom_tab_eb la.len μ (p - 1) (by omega) hl))
  · intro row hrow e he
    have hmem : e.1 ∈ revComp la.len (readingWord (groundRows μ.parts)) :=
      (ents_Pmix_eb _).subset (mem_ents'_eb hrow he)
    rw [revComp_ground_eb] at hmem
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hmem
    obtain ⟨l, ⟨i, hi, rfl⟩, hal⟩ := hmem
    have := (List.mem_replicate.mp hal).2
    simp only [SP.len] at *; omega

/-- **Lemma (lem:eqlen).** Here `S = arrayRows F`, row `i` 0-based, entry at content `t` in
  column `i + t` (0-based). -/
theorem lem_eqlen (la μ : SP) (h : μ.Subset la) (hlen : μ.len = la.len)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ) :
    (∀ i t, t < μ.part i → i + t + 1 ≤ la.len → ((arrayRows F).getD i []).getD t 0 = i + 1) ∧
    (∀ p, 1 ≤ p → (∀ q, p < q → q ≤ la.len → la.part (q - 1) = μ.part (q - 1)) →
      ∀ q, p < q → q ≤ la.len →
        ((arrayRows F).getD (q - 1) []).all (· == q) ∧
        ∀ i, i + 1 ≠ q → q ∉ (arrayRows F).getD i []) ∧
    (∀ p, 2 ≤ p → p ≤ la.len → (∀ q, p < q → q ≤ la.len → la.part (q - 1) = μ.part (q - 1)) →
      μ.part (p - 1) < la.part (p - 1) →
        wtL (arrayRows F) p ≤ min (μ.part 0 - p + 1) (la.part (p - 1) - 1)) := by
  have hB : IsBArray la μ F := by simpa [EB] using hF
  have hl : μ.parts.length = la.len := hlen
  refine ⟨fun i t ht hi => eqlen_a hB hlen i t ht hi, ?_, ?_⟩
  · intro p hp hq
    have key : ∀ m q, la.len - q = m → p < q → q ≤ la.len →
        ((arrayRows F).getD (q - 1) []).all (· == q) ∧
        ∀ i, i + 1 ≠ q → q ∉ (arrayRows F).getD i [] := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro q hm hpq hqn
        have hql : q - 1 < μ.parts.length := by omega
        have first : ∀ s (hs : s < μ.parts.get ⟨q - 1, hql⟩),
            q - 1 + 1 + (F ⟨⟨q - 1, hql⟩, ⟨s, hs⟩⟩).val = q := by
          intro s hs
          have hfit := (hB.fits ⟨⟨q - 1, hql⟩, ⟨s, hs⟩⟩).1
          simp only at hfit
          by_contra hne
          have hgt : q < q - 1 + 1 + (F ⟨⟨q - 1, hql⟩, ⟨s, hs⟩⟩).val := by omega
          have := (ih (la.len - (q - 1 + 1 + (F ⟨⟨q - 1, hql⟩, ⟨s, hs⟩⟩).val)) (by omega) _ rfl
            (by omega) (by omega)).2 (q - 1) (by omega)
          apply this
          rw [arrayRows_row F (q - 1) hql, List.mem_ofFn]
          exact ⟨⟨s, hs⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [arrayRows_row F (q - 1) hql, List.all_eq_true]
          intro x hx
          rw [List.mem_ofFn] at hx
          obtain ⟨⟨s, hs⟩, rfl⟩ := hx
          have := first s hs
          simp only [beq_iff_eq]
          exact this
        · intro i hiq hmem
          have hil : i < μ.parts.length := by
            by_contra hc
            rw [arrayRows_row_none F i (by omega)] at hmem
            simp at hmem
          rw [arrayRows_row F i hil, List.mem_ofFn] at hmem
          obtain ⟨⟨s, hs⟩, hseq⟩ := hmem
          simp only at hseq
          have hfit := hB.fits ⟨⟨i, hil⟩, ⟨s, hs⟩⟩
          simp only at hfit
          have hiF : i + (F ⟨⟨i, hil⟩, ⟨s, hs⟩⟩).val = q - 1 := by omega
          rw [hiF] at hfit
          have heqp := hq q hpq hqn
          have hsμ : s < μ.part i := by rw [part_eq_get' μ (i) hil]; exact hs
          by_cases hc : i + s + 1 ≤ la.len
          · have := eqlen_a hB hlen i s hsμ hc
            rw [arrayRows_getD F i s hil hs] at this
            omega
          · have hs' : i + s - (q - 1) < μ.parts.get ⟨q - 1, hql⟩ := by
              rw [← part_eq_get' μ _ hql]; omega
            have hc2 := col_chain hB (q - 1 - i) ⟨i, hil⟩ ⟨q - 1, hql⟩ s (i + s - (q - 1)) hs hs'
              (by simp; omega) (by simp; omega)
            have := first _ hs'
            omega
    intro q hpq hqn
    exact key _ q rfl hpq hqn
  · intro p hp2 hpn _ hlt
    rw [wtL_arrayRows_card]
    have hpl : p - 1 < μ.parts.length := by omega
    have hμp := part_pos μ hpl
    have hg0 := part_gap μ (k := 0) (i := p - 1) (by omega) hpl
    calc _ ≤ (Finset.Ico (p - 1) (p - 1 + min (μ.part 0 - p + 1) (la.part (p - 1) - 1))).card := by
          apply Finset.card_le_card_of_injOn (fun u => u.1.val + u.2.val)
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [coe_Ico, Set.mem_Ico]
            obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
            simp only at hu ⊢
            have hfit := hB.fits ⟨⟨i, hi⟩, ⟨s, hs⟩⟩
            simp only at hfit
            have hiF : i + (F ⟨⟨i, hi⟩, ⟨s, hs⟩⟩).val = p - 1 := by omega
            rw [hiF] at hfit
            have hsμ : s < μ.part i := by rw [part_eq_get' μ (i) hi]; exact hs
            have hgi := part_gap μ (k := 0) (i := i) (by omega) hi
            have hlow : p - 1 ≤ i + s := by
              by_contra hc
              have := eqlen_a hB hlen i s hsμ (by omega)
              rw [arrayRows_getD F i s hi hs] at this
              omega
            have hcase : i = p - 1 → s + 1 < la.part (p - 1) := by
              intro he; subst he; omega
            omega
          · intro u hu v hv huv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
            obtain ⟨⟨i', hi'⟩, ⟨s', hs'⟩⟩ := v
            simp only at hu hv huv
            rcases lt_trichotomy i i' with hlt' | heq | hgt
            · have := col_chain hB (i' - i) ⟨i, hi⟩ ⟨i', hi'⟩ s s' hs hs' (by simp; omega)
                (by simp; omega)
              omega
            · subst heq
              have : s = s' := by omega
              subst this
              rfl
            · have := col_chain hB (i - i') ⟨i', hi'⟩ ⟨i, hi⟩ s' s hs' hs (by simp; omega)
                (by simp; omega)
              omega
      _ = _ := by simp

/-- **Lemma (lem:rowsforced).** -/
theorem lem_rowsforced (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : F ∈ EB la μ) (t : ℕ) (ht : t ≤ μ.len)
    (hw : ∀ i, 1 ≤ i → i ≤ t → wtL (arrayRows F) i = μ.part (i - 1)) :
    ∀ i, 1 ≤ i → i ≤ t → (arrayRows F).getD (i - 1) [] = List.replicate (μ.part (i - 1)) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 hit
    have hil : i - 1 < μ.parts.length := by unfold SP.len at ht; omega
    have hw' := hw i hi1 hit
    rw [wtL_arrayRows, Finset.sum_eq_single ⟨i - 1, hil⟩] at hw'
    · rw [arrayRows_row F (i - 1) hil]
      have hlen : (List.ofFn fun t : Fin (μ.parts.get ⟨i - 1, hil⟩) =>
          (⟨i - 1, hil⟩ : Fin μ.parts.length).val + 1 +
            (F ⟨⟨i - 1, hil⟩, t⟩).val).length = μ.part (i - 1) := by
        rw [List.length_ofFn, part_eq_get' μ (i - 1) hil]
      rw [List.eq_replicate_iff]
      refine ⟨hlen, ?_⟩
      rw [← hlen] at hw'
      intro b hb
      exact ((List.count_eq_length.mp hw') b hb).symm
    · intro r _ hr
      apply List.count_eq_zero.mpr
      intro hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨s, hs⟩ := hmem
      have hr' : r.val ≠ i - 1 := fun h => hr (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hr' with hlt | hgt
      · have hrow := ih (r.val + 1) (by omega) (by omega) (by omega)
        rw [show r.val + 1 - 1 = r.val by omega, arrayRows_row F r.val r.isLt] at hrow
        have hm : i ∈ List.replicate (μ.part r.val) (r.val + 1) := by
          rw [← hrow, List.mem_ofFn]; exact ⟨s, hs⟩
        rw [List.mem_replicate] at hm
        omega
      · simp at hs; omega
    · intro h; exact absurd (mem_univ _) h

/-- **Proposition (prop:soot1).** If `ℓ(μ) = n` and `λ_i = μ_i` for `i ≥ 2`, then `|SOOT| = 1`. -/
theorem prop_soot1 (la μ : SP) (h : μ.Subset la) (hlen : μ.len = la.len)
    (heq : ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) :
    SP.sootCard la μ = 1 := by
  have hmstp : sootOne la μ hlen ∈ SP.MSTPL la.len μ.parts := by
    simpa [SP.MSTPL, MSTP] using sootOne_mstp la μ hlen
  have hmem : sootOne la μ hlen ∈ SP.SOOTL la μ.parts := by
    by_cases hl0 : 0 < μ.parts.length
    · rw [lem_firstrow la μ.parts hl0 μ.strict]
      refine ⟨hmstp, fun j hj => ?_⟩
      have hj' : j < μ.part 0 := by rw [part_eq_get' μ (0) hl0]; exact hj
      rw [sootOne_absv, f_eq_of la μ h hlen heq j hj']
      simp only
      omega
    · simp only [SP.SOOTL, SOOT, mem_filter]
      exact ⟨hmstp, fun u _ => absurd u.1.isLt (by omega)⟩
  unfold SP.sootCard
  rw [Finset.card_eq_one]
  exact ⟨_, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun T hT => soot1_uniq la μ h hlen heq T hT⟩⟩

/-! ### Helpers for `thm_strict` -/

/-- `Finset.mem_filter` for an arbitrary decidability instance. -/
theorem mem_filter_st {α : Type*} (p : α → Prop) (inst : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem cell_ext_st {ℓ : ℕ} {m : Fin ℓ → ℕ} (u v : Cell ℓ m) (h1 : u.1.val = v.1.val)
    (h2 : u.2.val = v.2.val) : u = v := by
  obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
  obtain ⟨⟨i', hi'⟩, ⟨s', hs'⟩⟩ := v
  have e1 : i = i' := h1
  subst e1
  have e2 : s = s' := h2
  subst e2
  rfl

theorem cell_lt_part_st (μ : SP) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    u.2.val < μ.part u.1.val := by
  rw [part_eq_get μ u.1]; exact u.2.isLt

theorem part_eq_zero_st (μ : SP) (i : ℕ) (h : μ.parts.length ≤ i) : μ.part i = 0 := by
  simp [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem f_le_f_st (la μ : SP) (h : μ.Subset la) (c : ℕ) : μ.f c ≤ la.f c := by
  by_contra hc
  have h1 := (lt_f_iff μ (μ.f c - 1) c).mp (by omega)
  have h2 := h.2 (μ.f c - 1)
  have h4 : μ.parts.length ≤ la.parts.length := h.1
  have h3 := (lt_f_iff la (μ.f c - 1) c).mpr ⟨by omega, by omega⟩
  omega

theorem f_zero_st (μ : SP) : μ.f 0 = μ.len := by
  have h1 := SP.f_le μ 0
  have hlen : μ.len = μ.parts.length := rfl
  rcases Nat.eq_zero_or_pos μ.parts.length with h0 | h0
  · omega
  · have := (lt_f_iff μ (μ.parts.length - 1) 0).mpr ⟨by omega, part_pos μ (by omega)⟩
    omega

/-! #### Codes -/

theorem cd_congr_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T T0 : Filling n ℓ m) (u : Cell ℓ m)
    (h : T u = T0 u) : T.cd u = T0.cd u ∧ T.absv u = T0.absv u ∧ T.pr u = T0.pr u := by
  simp [Filling.cd, Filling.absv, Filling.pr, h]

theorem absv_of_eq_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T : Filling n ℓ m) (u : Cell ℓ m) (a : ℕ)
    (ha : a < n) (b : Bool) (h : T u = (⟨a, ha⟩, b)) : T.absv u = a + 1 ∧ T.pr u = b := by
  simp [Filling.absv, Filling.pr, h]

theorem cd_le_of_lt_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T T' : Filling n ℓ m) (u v : Cell ℓ m)
    (h : T.absv u < T'.absv v) : T.cd u ≤ T'.cd v := by
  unfold Filling.cd
  cases T.pr u <;> cases T'.pr v <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem cd_le_of_le_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T T' : Filling n ℓ m) (u v : Cell ℓ m)
    (h : T.absv u ≤ T'.absv v) (hp : T'.pr v = false) : T.cd u ≤ T'.cd v := by
  unfold Filling.cd
  rw [hp]
  cases T.pr u <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `|T|` weakly increases down a column, iterated. -/
theorem col_abs_chain_st {n : ℕ} (μ : SP) (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hT : IsMSTP T) : ∀ d (i i' : Fin μ.parts.length) t t' (ht : t < μ.parts.get i)
      (ht' : t' < μ.parts.get i'), i.val + d = i'.val → i.val + t = i'.val + t' →
      T.absv ⟨i, ⟨t, ht⟩⟩ ≤ T.absv ⟨i', ⟨t', ht'⟩⟩ := by
  intro d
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
    have hi1 : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
    have hg := part_gap μ (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
    rw [part_eq_get μ i'] at hg
    have hmid : t - 1 < μ.parts.get ⟨i.val + 1, hi1⟩ := by
      rw [← part_eq_get' μ (i.val + 1) hi1]; omega
    have c1 := absv_le_of_cd_le T _ _
      (hT.col_mono i ⟨i.val + 1, hi1⟩ t (t - 1) ht hmid rfl (by simp; omega))
    have c2 := ih ⟨i.val + 1, hi1⟩ i' (t - 1) t' hmid ht' (by simp; omega) (by simp; omega)
    exact le_trans c1 c2

/-! #### Changing cells of the first row of a tableau in `SOOT` -/

/-- A tableau `T` that agrees with `T0 ∈ SOOT(λ/μ)` outside the first row lies in `SOOT(λ/μ)`,
  if the first row weakly increases, has no repeated `k'`, the changed cells are smaller in
  absolute value than the cells below them, the diagonal cell is unprimed, and the flag holds at
  the cells whose absolute value changed. -/
theorem modify_soot_st (la μ : SP) (hl : 0 < μ.parts.length)
    (T0 T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (h0 : T0 ∈ SP.SOOTL la μ.parts)
    (hagree : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val ≠ 0 → T u = T0 u)
    (hR : ∀ (t : ℕ) (ht : t + 1 < μ.parts.get ⟨0, hl⟩),
      (T ⟨⟨0, hl⟩, ⟨t, Nat.lt_of_succ_lt ht⟩⟩ = T0 ⟨⟨0, hl⟩, ⟨t, Nat.lt_of_succ_lt ht⟩⟩ ∧
        T ⟨⟨0, hl⟩, ⟨t + 1, ht⟩⟩ = T0 ⟨⟨0, hl⟩, ⟨t + 1, ht⟩⟩) ∨
      T.cd ⟨⟨0, hl⟩, ⟨t, Nat.lt_of_succ_lt ht⟩⟩ ≤ T.cd ⟨⟨0, hl⟩, ⟨t + 1, ht⟩⟩)
    (hP : ∀ (t t' : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩) (ht' : t' < μ.parts.get ⟨0, hl⟩), t < t' →
      (T ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = T0 ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ ∧
        T ⟨⟨0, hl⟩, ⟨t', ht'⟩⟩ = T0 ⟨⟨0, hl⟩, ⟨t', ht'⟩⟩) ∨
      (T.pr ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = true → T.pr ⟨⟨0, hl⟩, ⟨t', ht'⟩⟩ = true →
        T.absv ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ ≠ T.absv ⟨⟨0, hl⟩, ⟨t', ht'⟩⟩))
    (hC : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩) (i' : Fin μ.parts.length) (t' : ℕ)
      (ht' : t' < μ.parts.get i'), i'.val = 1 → t = t' + 1 →
      T ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = T0 ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ ∨
      T.absv ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ < T0.absv ⟨i', ⟨t', ht'⟩⟩)
    (hD : ∀ h : 0 < μ.parts.get ⟨0, hl⟩, T.pr ⟨⟨0, hl⟩, ⟨0, h⟩⟩ = false)
    (hF : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩),
      T.absv ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = T0.absv ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ ∨
      la.len + 1 - la.f t ≤ T.absv ⟨⟨0, hl⟩, ⟨t, ht⟩⟩) :
    T ∈ SP.SOOTL la μ.parts := by
  have hM0 : IsMSTP T0 := by
    have := Finset.mem_of_mem_filter _ h0
    simpa [MSTP] using this
  have hflag0 := ((lem_firstrow la μ.parts hl μ.strict T0).mp h0).2
  have key : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val ≠ 0 →
      T.cd u = T0.cd u ∧ T.absv u = T0.absv u ∧ T.pr u = T0.pr u :=
    fun u hu => cd_congr_st T T0 u (hagree u hu)
  have hM : IsMSTP T := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i t ht
      by_cases hi : i.val = 0
      · obtain ⟨iv, hiv⟩ := i
        have hi0 : iv = 0 := hi
        subst hi0
        rcases hR t ht with e | e
        · rw [(cd_congr_st T T0 _ e.1).1, (cd_congr_st T T0 _ e.2).1]
          exact hM0.row_mono _ t ht
        · exact e
      · rw [(key ⟨i, ⟨t, Nat.lt_of_succ_lt ht⟩⟩ hi).1, (key ⟨i, ⟨t + 1, ht⟩⟩ hi).1]
        exact hM0.row_mono i t ht
    · intro i i' t t' ht ht' h1 h2
      have hi' : i'.val ≠ 0 := by omega
      rw [(key ⟨i', ⟨t', ht'⟩⟩ hi').1]
      by_cases hi : i.val = 0
      · obtain ⟨iv, hiv⟩ := i
        have hi0 : iv = 0 := hi
        subst hi0
        have h1' : 0 + 1 = i'.val := h1
        have h2' : 0 + t = i'.val + t' := h2
        rcases hC t ht i' t' ht' (by omega) (by omega) with e | e
        · rw [(cd_congr_st T T0 _ e).1]
          exact hM0.col_mono _ i' t t' ht ht' h1 h2
        · exact cd_le_of_lt_st T T0 _ _ e
      · rw [(key ⟨i, ⟨t, ht⟩⟩ hi).1]
        exact hM0.col_mono i i' t t' ht ht' h1 h2
    · intro i t t' ht ht' htt hp hp'
      by_cases hi : i.val = 0
      · obtain ⟨iv, hiv⟩ := i
        have hi0 : iv = 0 := hi
        subst hi0
        rcases hP t t' ht ht' htt with e | e
        · rw [(cd_congr_st T T0 _ e.1).2.2] at hp
          rw [(cd_congr_st T T0 _ e.2).2.2] at hp'
          rw [(cd_congr_st T T0 _ e.1).2.1, (cd_congr_st T T0 _ e.2).2.1]
          exact hM0.primed_row _ t t' ht ht' htt hp hp'
        · exact e hp hp'
      · rw [(key ⟨i, ⟨t, ht⟩⟩ hi).2.2] at hp
        rw [(key ⟨i, ⟨t', ht'⟩⟩ hi).2.2] at hp'
        rw [(key ⟨i, ⟨t, ht⟩⟩ hi).2.1, (key ⟨i, ⟨t', ht'⟩⟩ hi).2.1]
        exact hM0.primed_row i t t' ht ht' htt hp hp'
    · intro i i' t t' ht ht' hii h2 hp hp'
      have hii' : i.val < i'.val := hii
      have hi' : i'.val ≠ 0 := by omega
      rw [(key ⟨i', ⟨t', ht'⟩⟩ hi').2.2] at hp'
      rw [(key ⟨i', ⟨t', ht'⟩⟩ hi').2.1]
      by_cases hi : i.val = 0
      · obtain ⟨iv, hiv⟩ := i
        have hi0 : iv = 0 := hi
        subst hi0
        have h2' : 0 + t = i'.val + t' := h2
        have h1l : 1 < μ.parts.length := by have := i'.isLt; omega
        have hg := part_gap μ (k := 1) (i := i'.val) (by omega) i'.isLt
        rw [part_eq_get μ i'] at hg
        have hmid : t - 1 < μ.parts.get ⟨1, h1l⟩ := by
          rw [← part_eq_get' μ 1 h1l]; omega
        rcases hC t ht ⟨1, h1l⟩ (t - 1) hmid rfl (by omega) with e | e
        · rw [(cd_congr_st T T0 _ e).2.2] at hp
          rw [(cd_congr_st T T0 _ e).2.1]
          exact hM0.unprimed_col _ i' t t' ht ht' hii h2 hp hp'
        · have hc := col_abs_chain_st μ T0 hM0 (i'.val - 1) ⟨1, h1l⟩ i' (t - 1) t' hmid ht'
            (by simp; omega) (by simp; omega)
          omega
      · rw [(key ⟨i, ⟨t, ht⟩⟩ hi).2.2] at hp
        rw [(key ⟨i, ⟨t, ht⟩⟩ hi).2.1]
        exact hM0.unprimed_col i i' t t' ht ht' hii h2 hp hp'
    · intro i h
      by_cases hi : i.val = 0
      · obtain ⟨iv, hiv⟩ := i
        have hi0 : iv = 0 := hi
        subst hi0
        exact hD h
      · rw [(key ⟨i, ⟨0, h⟩⟩ hi).2.2]
        exact hM0.diag i h
  rw [lem_firstrow la μ.parts hl μ.strict]
  refine ⟨by simpa [SP.MSTPL, MSTP] using hM, fun j hj => ?_⟩
  rcases hF j hj with e | e
  · rw [e]; exact hflag0 j hj
  · exact e

/-- Weights of two tableaux that differ in two cells. -/
theorem wt_modify_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T T0 : Filling n ℓ m) (c0 c1 : Cell ℓ m)
    (hne : c0 ≠ c1) (hagree : ∀ u, u ≠ c0 → u ≠ c1 → T.absv u = T0.absv u) (k : ℕ) :
    (univ.filter fun u => T.absv u = k).card + (if T0.absv c0 = k then 1 else 0)
        + (if T0.absv c1 = k then 1 else 0) =
      (univ.filter fun u => T0.absv u = k).card + (if T.absv c0 = k then 1 else 0)
        + (if T.absv c1 = k then 1 else 0) := by
  have e1 : ∀ g : Cell ℓ m → ℕ,
      ∑ u, g u = g c0 + g c1 + ∑ u ∈ (univ.erase c0).erase c1, g u := by
    intro g
    rw [← Finset.add_sum_erase univ g (mem_univ c0),
      ← Finset.add_sum_erase (univ.erase c0) g (mem_erase.mpr ⟨hne.symm, mem_univ c1⟩)]
    omega
  have e2 : ∑ u ∈ (univ.erase c0).erase c1, (if T.absv u = k then 1 else 0) =
      ∑ u ∈ (univ.erase c0).erase c1, (if T0.absv u = k then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_erase] at hu
    rw [hagree u hu.2.1 hu.1]
  have e3 := e1 (fun u => if T.absv u = k then 1 else 0)
  have e4 := e1 (fun u => if T0.absv u = k then 1 else 0)
  rw [card_filter, card_filter]
  beta_reduce at e3 e4
  omega

/-! #### The tableau `T_0` -/

/-- The tableau `T_0`, given explicitly: `|T_0(i, t)| = n - f_t(μ) + i` (rows from `1`), primed
  at the cells of content `t > 0` with `f_t(μ) < f_{t-1}(μ)`. By `lem_ground` and `lem_diag` this
  is `Φ(S_0)`; only membership in `SOOT(λ/μ)` is used below. -/
def ground_st (la μ : SP) (h : μ.len ≤ la.len) :
    Filling la.len μ.parts.length (fun i => μ.parts.get i) := fun u =>
  (⟨la.len - μ.f u.2.val + u.1.val, by
      have h1 := cell_lt_f μ u
      have h2 := SP.f_le μ u.2.val
      omega⟩,
    decide (0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1)))

theorem ground_absv_st (la μ : SP) (h : μ.len ≤ la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (ground_st la μ h).absv u = la.len - μ.f u.2.val + u.1.val + 1 := rfl

theorem ground_pr_st (la μ : SP) (h : μ.len ≤ la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (ground_st la μ h).pr u = decide (0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1)) := rfl

theorem ground_pr_false_st (la μ : SP) (h : μ.len ≤ la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i))
    (hh : ¬ (0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1))) : (ground_st la μ h).pr u = false := by
  rw [ground_pr_st]; exact decide_eq_false hh

theorem ground_pr_true_st (la μ : SP) (h : μ.len ≤ la.len)
    (u : Cell μ.parts.length (fun i => μ.parts.get i))
    (hh : (ground_st la μ h).pr u = true) : 0 < u.2.val ∧ μ.f u.2.val < μ.f (u.2.val - 1) := by
  rw [ground_pr_st] at hh; exact of_decide_eq_true hh

theorem ground_mstp_st (la μ : SP) (h : μ.len ≤ la.len) : IsMSTP (ground_st la μ h) := by
  have hfl : ∀ c, μ.f c ≤ la.len := fun c => le_trans (SP.f_le μ c) h
  constructor
  · intro i t h
    have a1 := μ.f_anti (show t ≤ t + 1 by omega)
    have a2 := f_succ_le μ t
    have a3 := hfl t
    have h' : t + 1 < μ.parts.get i := h
    have ht0 : t < μ.parts.get i := by omega
    have a4 := cell_lt_f μ ⟨i, ⟨t, ht0⟩⟩
    simp only at a4
    simp only [Filling.cd, ground_absv_st]
    have q1 := ground_pr_st la μ ‹_› ⟨i, ⟨t, ht0⟩⟩
    have q2 := ground_pr_st la μ ‹_› ⟨i, ⟨t + 1, h⟩⟩
    revert q1 q2
    cases (ground_st la μ ‹_›).pr ⟨i, ⟨t, ht0⟩⟩ <;> cases (ground_st la μ ‹_›).pr ⟨i, ⟨t + 1, h⟩⟩ <;>
      intro q1 q2 <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;>
      simp at q1 q2 <;> omega
  · intro i i' t t' ht ht' h1 h2
    have ht0 : t = t' + 1 := by omega
    subst ht0
    have a1 := μ.f_anti (show t' ≤ t' + 1 by omega)
    have a2 := f_succ_le μ t'
    have a3 := hfl t'
    have a4 := cell_lt_f μ ⟨i, ⟨t' + 1, ht⟩⟩
    simp only at a4
    simp only [Filling.cd, ground_absv_st]
    have q1 := ground_pr_st la μ h ⟨i, ⟨t' + 1, ht⟩⟩
    have q2 := ground_pr_st la μ h ⟨i', ⟨t', ht'⟩⟩
    revert q1 q2
    cases (ground_st la μ h).pr ⟨i, ⟨t' + 1, ht⟩⟩ <;> cases (ground_st la μ h).pr ⟨i', ⟨t', ht'⟩⟩ <;>
      intro q1 q2 <;> simp only [code, Bool.false_eq_true, ↓reduceIte] <;>
      simp at q1 q2 <;> omega
  · intro i t t' ht ht' htt hp hp' habs
    simp only [ground_pr_st, decide_eq_true_eq] at hp hp'
    simp only [ground_absv_st] at habs
    have a1 := μ.f_anti (show t ≤ t' - 1 by omega)
    have a3 := hfl t
    have a4 := hfl t'
    have a5 := cell_lt_f μ ⟨i, ⟨t, ht⟩⟩
    have a6 := cell_lt_f μ ⟨i, ⟨t', ht'⟩⟩
    simp only at a5 a6
    omega
  · intro i i' t t' ht ht' hii h2 hp hp' habs
    simp only [ground_pr_st, decide_eq_false_iff_not, not_and, not_lt] at hp hp'
    simp only [ground_absv_st] at habs
    rw [Fin.lt_def] at hii
    have hpt := hp (by omega)
    have a1 := f_add_le μ t' (t - 1 - t')
    rw [show t' + (t - 1 - t') = t - 1 by omega] at a1
    have a2 := μ.f_anti (show t - 1 ≤ t by omega)
    have a3 := hfl t
    have a4 := hfl t'
    have a5 := cell_lt_f μ ⟨i, ⟨t, ht⟩⟩
    have a6 := cell_lt_f μ ⟨i', ⟨t', ht'⟩⟩
    simp only at a5 a6
    omega
  · intro i h
    simp [ground_pr_st]

theorem ground_soot_st (la μ : SP) (h : μ.Subset la) (hl : 0 < μ.parts.length) :
    ground_st la μ h.1 ∈ SP.SOOTL la μ.parts := by
  rw [lem_firstrow la μ.parts hl μ.strict]
  refine ⟨by simpa [SP.MSTPL, MSTP] using ground_mstp_st la μ h.1, fun j hj => ?_⟩
  rw [ground_absv_st]
  have h1 := f_le_f_st la μ h j
  have h2 := SP.f_le la j
  simp only
  omega

/-- `wt(T_0)_{n+1-q} = μ_q`. -/
theorem ground_wt_st (la μ : SP) (h : μ.len ≤ la.len) (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ la.len) :
    (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) =>
      (ground_st la μ h).absv u = la.len + 1 - q).card = μ.part (q - 1) := by
  have h3 : μ.len ≤ la.len := h
  apply le_antisymm
  · rw [← Finset.card_range (μ.part (q - 1))]
    apply Finset.card_le_card_of_injOn (fun u => u.2.val)
    · intro u hu
      have hu' : la.len - μ.f u.2.val + u.1.val + 1 = la.len + 1 - q :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      apply Finset.mem_coe.mpr
      apply Finset.mem_range.mpr
      have h1 := cell_lt_f μ u
      have h2 := SP.f_le μ u.2.val
      exact ((lt_f_iff μ (q - 1) u.2.val).mp (by omega)).2
    · intro u hu v hv huv
      have hu' : la.len - μ.f u.2.val + u.1.val + 1 = la.len + 1 - q :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hv' : la.len - μ.f v.2.val + v.1.val + 1 = la.len + 1 - q :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have huv' : u.2.val = v.2.val := huv
      have h1 := cell_lt_f μ u
      have h1' := cell_lt_f μ v
      have h2 := SP.f_le μ u.2.val
      have h2' := SP.f_le μ v.2.val
      rw [huv'] at hu' h1 h2
      exact cell_ext_st u v (by omega) huv'
  · rw [← Finset.card_range (μ.part (q - 1))]
    apply Finset.card_le_card_of_surjOn (fun u => u.2.val)
    intro t ht
    have ht' : t < μ.part (q - 1) := Finset.mem_range.mp (Finset.mem_coe.mp ht)
    have hq : q - 1 < μ.f t := (lt_f_iff μ (q - 1) t).mpr ⟨lt_len_of_lt_part μ ht', ht'⟩
    have hc := (lt_f_iff μ (μ.f t - q) t).mp (by omega)
    have hc2 : t < μ.parts.get ⟨μ.f t - q, hc.1⟩ := by
      rw [← part_eq_get' μ _ hc.1]; exact hc.2
    refine ⟨⟨⟨μ.f t - q, hc.1⟩, ⟨t, hc2⟩⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_univ _, ?_⟩), rfl⟩
    have h2 := SP.f_le μ t
    show la.len - μ.f t + (μ.f t - q) + 1 = la.len + 1 - q
    omega

/-! #### Case (i) -/

theorem absv_of_eq'_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} {T : Filling n ℓ m} {u : Cell ℓ m} {a : ℕ}
    {ha : a < n} {b : Bool} (h : T u = (⟨a, ha⟩, b)) : T.absv u = a + 1 ∧ T.pr u = b :=
  absv_of_eq_st T u a ha b h

theorem absv_of_eq2_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} {T T0 : Filling n ℓ m} {u : Cell ℓ m}
    {y : Bool} (h : T u = ((T0 u).1, y)) : T.absv u = T0.absv u ∧ T.pr u = y := by
  simp [Filling.absv, Filling.pr, h]

/-- Replace the entries of the cells in a region `c` by the values `v`. -/
def override_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T0 : Filling n ℓ m) (c : Cell ℓ m → Prop)
    [DecidablePred c] (v : Cell ℓ m → Fin n × Bool) : Filling n ℓ m :=
  fun u => if c u then v u else T0 u

theorem override_pos_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T0 : Filling n ℓ m) (c : Cell ℓ m → Prop)
    [DecidablePred c] (v : Cell ℓ m → Fin n × Bool) (u : Cell ℓ m) (hu : c u) :
    override_st T0 c v u = v u := by
  simp [override_st, hu]

theorem override_neg_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T0 : Filling n ℓ m) (c : Cell ℓ m → Prop)
    [DecidablePred c] (v : Cell ℓ m → Fin n × Bool) (u : Cell ℓ m) (hu : ¬ c u) :
    override_st T0 c v u = T0 u := by
  simp [override_st, hu]

/-- The tableau `T*` of case (i): `T_0` with an unprimed `n + 1 - p` in the cells of contents
  `μ_p ≤ c < J` of the first row. -/
def Ti_st (la μ : SP) (h : μ.len ≤ la.len) (p J : ℕ) (hp : 1 ≤ p) (hn : 0 < la.len) :
    Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
  override_st (ground_st la μ h)
    (fun u => u.1.val = 0 ∧ μ.part (p - 1) ≤ u.2.val ∧ u.2.val < J)
    (fun _ => (⟨la.len - p, by omega⟩, false))

theorem Ti_soot_st (la μ : SP) (h : μ.Subset la) (p J : ℕ) (hp : 1 ≤ p) (hn : 0 < la.len)
    (hpl : p ≤ μ.parts.length) (hJ : J ≤ la.part (p - 1)) :
    Ti_st la μ h.1 p J hp hn ∈ SP.SOOTL la μ.parts := by
  have hl : 0 < μ.parts.length := by omega
  have hlen : μ.parts.length ≤ la.parts.length := h.1
  have hlen' : la.len = la.parts.length := rfl
  have hpos : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩), μ.part (p - 1) ≤ t → t < J →
      Ti_st la μ h.1 p J hp hn ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = (⟨la.len - p, by omega⟩, false) :=
    fun t ht h1 h2 => override_pos_st _ _ _ _ ⟨rfl, h1, h2⟩
  have hneg : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩), ¬ (μ.part (p - 1) ≤ t ∧ t < J) →
      Ti_st la μ h.1 p J hp hn ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = ground_st la μ h.1 ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ :=
    fun t ht hc => override_neg_st _ _ _ _ (fun hh => hc hh.2)
  have hfl : ∀ c, μ.f c ≤ μ.parts.length := fun c => SP.f_le μ c
  have hA1 : ∀ t, t < μ.part (p - 1) ↔ p ≤ μ.f t := by
    intro t
    have := lt_f_iff μ (p - 1) t
    constructor
    · intro ht
      have := this.mpr ⟨by omega, ht⟩
      omega
    · intro ht
      exact (this.mp (by omega)).2
  have hA2 : ∀ s, μ.part (p - 1) ≤ s + 1 → μ.f s ≤ p := by
    intro s hs
    by_contra hc
    have h1 := (lt_f_iff μ p s).mp (by omega)
    have h2 := SP.part_lt μ (i := p - 1) (j := p) (by omega) h1.1
    omega
  have hpa : 0 < μ.part (p - 1) := part_pos μ (by omega)
  apply modify_soot_st la μ hl (ground_st la μ h.1) _ (ground_soot_st la μ h hl)
  · intro u hu
    exact override_neg_st _ _ _ u (fun hc => hu hc.1)
  · intro t ht
    have ht0 : t < μ.parts.get ⟨0, hl⟩ := Nat.lt_of_succ_lt ht
    by_cases c1 : μ.part (p - 1) ≤ t ∧ t < J
    · right
      by_cases c2 : μ.part (p - 1) ≤ t + 1 ∧ t + 1 < J
      · refine cd_le_of_le_st _ _ _ _ (le_of_eq ?_) (absv_of_eq'_st (hpos (t + 1) ht c2.1 c2.2)).2
        rw [(absv_of_eq'_st (hpos t ht0 c1.1 c1.2)).1,
          (absv_of_eq'_st (hpos (t + 1) ht c2.1 c2.2)).1]
      · apply cd_le_of_lt_st
        rw [(absv_of_eq'_st (hpos t ht0 c1.1 c1.2)).1,
          (cd_congr_st _ _ _ (hneg (t + 1) ht c2)).2.1, ground_absv_st]
        have e1 := hA1 (t + 1)
        have e2 := hfl (t + 1)
        show la.len - p + 1 < la.len - μ.f (t + 1) + 0 + 1
        omega
    · by_cases c2 : μ.part (p - 1) ≤ t + 1 ∧ t + 1 < J
      · right
        refine cd_le_of_le_st _ _ _ _ ?_ (absv_of_eq'_st (hpos (t + 1) ht c2.1 c2.2)).2
        rw [(cd_congr_st _ _ _ (hneg t ht0 c1)).2.1,
          (absv_of_eq'_st (hpos (t + 1) ht c2.1 c2.2)).1, ground_absv_st]
        have e1 := hA1 t
        show la.len - μ.f t + 0 + 1 ≤ la.len - p + 1
        omega
      · left
        exact ⟨hneg t ht0 c1, hneg (t + 1) ht c2⟩
  · intro t t' ht ht' htt
    by_cases c1 : μ.part (p - 1) ≤ t ∧ t < J
    · right
      intro hp1 _
      rw [(absv_of_eq'_st (hpos t ht c1.1 c1.2)).2] at hp1
      exact absurd hp1 (by decide)
    · by_cases c2 : μ.part (p - 1) ≤ t' ∧ t' < J
      · right
        intro _ hp2
        rw [(absv_of_eq'_st (hpos t' ht' c2.1 c2.2)).2] at hp2
        exact absurd hp2 (by decide)
      · left
        exact ⟨hneg t ht c1, hneg t' ht' c2⟩
  · intro t ht i' t' ht' hi' htt'
    by_cases c1 : μ.part (p - 1) ≤ t ∧ t < J
    · right
      rw [(absv_of_eq'_st (hpos t ht c1.1 c1.2)).1, ground_absv_st]
      have e1 := hA2 t' (by omega)
      have e2 := hfl t'
      show la.len - p + 1 < la.len - μ.f t' + i'.val + 1
      omega
    · left
      exact hneg t ht c1
  · intro h0
    rw [(cd_congr_st _ _ _ (hneg 0 h0 (by omega))).2.2]
    exact ground_pr_false_st la μ h.1 _ (fun hh => absurd hh.1 (lt_irrefl 0))
  · intro t ht
    by_cases c1 : μ.part (p - 1) ≤ t ∧ t < J
    · right
      rw [(absv_of_eq'_st (hpos t ht c1.1 c1.2)).1]
      have e1 := (lt_f_iff la (p - 1) t).mpr ⟨by omega, by omega⟩
      omega
    · left
      exact (cd_congr_st _ _ _ (hneg t ht c1)).2.1

/-- `wt(T*)_{n+1-p} ≥ J`: every content `< J` has a cell with `|T*| = n + 1 - p`. -/
theorem Ti_wt_st (la μ : SP) (h : μ.Subset la) (p J : ℕ) (hp : 1 ≤ p) (hn : 0 < la.len)
    (hpl : p ≤ μ.parts.length) (hJ : J ≤ μ.part 0) :
    J ≤ (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) =>
      (Ti_st la μ h.1 p J hp hn).absv u = la.len + 1 - p).card := by
  have hl : 0 < μ.parts.length := by omega
  have hlen : μ.parts.length ≤ la.parts.length := h.1
  have hlen' : la.len = la.parts.length := rfl
  conv_lhs => rw [← Finset.card_range J]
  apply Finset.card_le_card_of_surjOn (fun u => u.2.val)
  intro t ht
  have ht' : t < J := Finset.mem_range.mp (Finset.mem_coe.mp ht)
  by_cases hta : t < μ.part (p - 1)
  · have hq : p - 1 < μ.f t := (lt_f_iff μ (p - 1) t).mpr ⟨by omega, hta⟩
    have hc := (lt_f_iff μ (μ.f t - p) t).mp (by omega)
    have hc2 : t < μ.parts.get ⟨μ.f t - p, hc.1⟩ := by
      rw [← part_eq_get' μ _ hc.1]; exact hc.2
    refine ⟨⟨⟨μ.f t - p, hc.1⟩, ⟨t, hc2⟩⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_univ _, ?_⟩), rfl⟩
    have e : Ti_st la μ h.1 p J hp hn ⟨⟨μ.f t - p, hc.1⟩, ⟨t, hc2⟩⟩ =
        ground_st la μ h.1 ⟨⟨μ.f t - p, hc.1⟩, ⟨t, hc2⟩⟩ :=
      override_neg_st _ _ _ _ (fun hh => absurd hta (Nat.not_lt.mpr hh.2.1))
    have h2 := SP.f_le μ t
    have h3 : μ.len = μ.parts.length := rfl
    show (Ti_st la μ h.1 p J hp hn).absv ⟨⟨μ.f t - p, hc.1⟩, ⟨t, hc2⟩⟩ = la.len + 1 - p
    rw [(cd_congr_st _ _ _ e).2.1]
    show la.len - μ.f t + (μ.f t - p) + 1 = la.len + 1 - p
    omega
  · have ht0 : t < μ.parts.get ⟨0, hl⟩ := by
      rw [← part_eq_get' μ 0 hl]; omega
    refine ⟨⟨⟨0, hl⟩, ⟨t, ht0⟩⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_univ _, ?_⟩), rfl⟩
    have e : Ti_st la μ h.1 p J hp hn ⟨⟨0, hl⟩, ⟨t, ht0⟩⟩ = (⟨la.len - p, by omega⟩, false) :=
      override_pos_st _ _ _ _ ⟨rfl, Nat.le_of_not_lt hta, ht'⟩
    show (Ti_st la μ h.1 p J hp hn).absv ⟨⟨0, hl⟩, ⟨t, ht0⟩⟩ = la.len + 1 - p
    rw [(absv_of_eq'_st e).1]
    omega

/-! #### Case (ii) -/

/-- Number of cells with `|T| = k`. -/
def wtF_st {n ℓ : ℕ} {m : Fin ℓ → ℕ} (T : Filling n ℓ m) (k : ℕ) : ℕ :=
  (univ.filter fun u => T.absv u = k).card

/-- The tableaux `T_x`, `T_{x,y}` of case (ii): `T_0` with `T(1,1) = k_0`, `T(1,2) = x`
  (`|x| = k_0 + 1`) and, if `b`, the mark of `T(1,3)` set to `y`; here `k_0 = n - ℓ`. -/
def Tii_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) : Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
  override_st (ground_st la μ h)
    (fun u => u.1.val = 0 ∧ (u.2.val ≤ 1 ∨ (u.2.val = 2 ∧ b = true)))
    (fun u => if u.2.val = 0 then (⟨la.len - μ.len - 1, by omega⟩, false)
      else if u.2.val = 1 then (⟨la.len - μ.len, by omega⟩, x)
      else ((ground_st la μ h u).1, y))

theorem Tii_0_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (hl : 0 < μ.parts.length) (ht : 0 < μ.parts.get ⟨0, hl⟩) :
    Tii_st la μ h hμ hlt x y b ⟨⟨0, hl⟩, ⟨0, ht⟩⟩ = (⟨la.len - μ.len - 1, by omega⟩, false) := by
  simp [Tii_st, override_st]

theorem Tii_1_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (hl : 0 < μ.parts.length) (ht : 1 < μ.parts.get ⟨0, hl⟩) :
    Tii_st la μ h hμ hlt x y b ⟨⟨0, hl⟩, ⟨1, ht⟩⟩ = (⟨la.len - μ.len, by omega⟩, x) := by
  simp [Tii_st, override_st]

theorem Tii_2_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (hl : 0 < μ.parts.length) (hb : b = true) (ht : 2 < μ.parts.get ⟨0, hl⟩) :
    Tii_st la μ h hμ hlt x y b ⟨⟨0, hl⟩, ⟨2, ht⟩⟩ =
      ((ground_st la μ h ⟨⟨0, hl⟩, ⟨2, ht⟩⟩).1, y) := by
  subst hb
  simp [Tii_st, override_st]

theorem Tii_else_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (u : Cell μ.parts.length (fun i => μ.parts.get i))
    (hc : ¬ (u.1.val = 0 ∧ (u.2.val ≤ 1 ∨ (u.2.val = 2 ∧ b = true)))) :
    Tii_st la μ h hμ hlt x y b u = ground_st la μ h u := by
  unfold Tii_st
  exact override_neg_st _ _ _ u hc

theorem Tii_soot_st (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (hb : b = true → μ.f 1 + 1 = μ.len ∧ μ.f 2 + 1 = μ.len) :
    Tii_st la μ h.1 hμ hlt x y b ∈ SP.SOOTL la μ.parts := by
  have hl : 0 < μ.parts.length := hμ
  have hlen : μ.len = μ.parts.length := rfl
  have hlen' : la.len = la.parts.length := rfl
  have hf0 : μ.f 0 = μ.len := f_zero_st μ
  have hfl : ∀ c, μ.f c ≤ μ.len := fun c => SP.f_le μ c
  have hv0 := Tii_0_st la μ h.1 hμ hlt x y b hl
  have hv1 := Tii_1_st la μ h.1 hμ hlt x y b hl
  have hv2 := Tii_2_st la μ h.1 hμ hlt x y b hl
  have hvn : ∀ (t : ℕ) (ht : t < μ.parts.get ⟨0, hl⟩), ¬ (t ≤ 1 ∨ (t = 2 ∧ b = true)) →
      Tii_st la μ h.1 hμ hlt x y b ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ = ground_st la μ h.1 ⟨⟨0, hl⟩, ⟨t, ht⟩⟩ :=
    fun t ht hc => Tii_else_st la μ h.1 hμ hlt x y b _ (fun hh => hc hh.2)
  have hnot : ∀ t, 3 ≤ t → ¬ (t ≤ 1 ∨ (t = 2 ∧ b = true)) :=
    fun t ht hc => hc.elim (fun h => by omega) (fun h => by have := h.1; omega)
  have hnot2 : ¬ b = true → ¬ ((2 : ℕ) ≤ 1 ∨ ((2 : ℕ) = 2 ∧ b = true)) :=
    fun hb' hc => hc.elim (fun h => by omega) (fun h => hb' h.2)
  apply modify_soot_st la μ hl (ground_st la μ h.1) _ (ground_soot_st la μ h hl)
  · intro u hu
    exact Tii_else_st la μ h.1 hμ hlt x y b u (fun hc => hu hc.1)
  · intro t ht
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · interval_cases t
      · right
        apply cd_le_of_lt_st
        rw [(absv_of_eq'_st (hv0 (Nat.lt_of_succ_lt ht))).1, (absv_of_eq'_st (hv1 ht)).1]
        omega
      · by_cases hb' : b = true
        · right
          apply cd_le_of_lt_st
          rw [(absv_of_eq'_st (hv1 (Nat.lt_of_succ_lt ht))).1, (absv_of_eq2_st (hv2 hb' ht)).1,
            ground_absv_st]
          have := (hb hb').2
          show la.len - μ.len + 1 < la.len - μ.f 2 + 0 + 1
          omega
        · right
          have e2 := hvn 2 ht (hnot2 hb')
          by_cases hf : μ.f 2 < μ.len
          · apply cd_le_of_lt_st
            rw [(absv_of_eq'_st (hv1 (Nat.lt_of_succ_lt ht))).1, (cd_congr_st _ _ _ e2).2.1,
              ground_absv_st]
            show la.len - μ.len + 1 < la.len - μ.f 2 + 0 + 1
            omega
          · refine cd_le_of_le_st _ _ _ _ ?_ ?_
            · rw [(absv_of_eq'_st (hv1 (Nat.lt_of_succ_lt ht))).1, (cd_congr_st _ _ _ e2).2.1,
                ground_absv_st]
              have := hfl 2
              show la.len - μ.len + 1 ≤ la.len - μ.f 2 + 0 + 1
              omega
            · rw [(cd_congr_st _ _ _ e2).2.2]
              refine ground_pr_false_st la μ h.1 _ (fun hh => ?_)
              have h1 : μ.f 2 < μ.f 1 := hh.2
              have := hfl 1
              omega
      · by_cases hb' : b = true
        · right
          have e3 := hvn 3 ht (hnot 3 (le_refl 3))
          obtain ⟨hb1, hb2⟩ := hb hb'
          by_cases hf : μ.f 3 < μ.f 2
          · apply cd_le_of_lt_st
            rw [(absv_of_eq2_st (hv2 hb' (Nat.lt_of_succ_lt ht))).1, (cd_congr_st _ _ _ e3).2.1,
              ground_absv_st, ground_absv_st]
            show la.len - μ.f 2 + 0 + 1 < la.len - μ.f 3 + 0 + 1
            omega
          · refine cd_le_of_le_st _ _ _ _ ?_ ?_
            · rw [(absv_of_eq2_st (hv2 hb' (Nat.lt_of_succ_lt ht))).1,
                (cd_congr_st _ _ _ e3).2.1, ground_absv_st, ground_absv_st]
              have := μ.f_anti (show 2 ≤ 3 by omega)
              show la.len - μ.f 2 + 0 + 1 ≤ la.len - μ.f 3 + 0 + 1
              omega
            · rw [(cd_congr_st _ _ _ e3).2.2]
              exact ground_pr_false_st la μ h.1 _ (fun hh => hf hh.2)
        · left
          exact ⟨hvn 2 _ (hnot2 hb'), hvn 3 ht (hnot 3 (le_refl 3))⟩
    · left
      exact ⟨hvn t _ (hnot t h3), hvn (t + 1) ht (hnot (t + 1) (by omega))⟩
  · intro t t' ht ht' htt
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · interval_cases t
      · right
        intro hp1 _
        rw [(absv_of_eq'_st (hv0 ht)).2] at hp1
        exact absurd hp1 (by decide)
      · right
        intro _ hp2
        rw [(absv_of_eq'_st (hv1 ht)).1]
        by_cases c : t' = 2 ∧ b = true
        · obtain ⟨rfl, hb'⟩ := c
          rw [(absv_of_eq2_st (hv2 hb' ht')).1, ground_absv_st]
          have := (hb hb').2
          show la.len - μ.len + 1 ≠ la.len - μ.f 2 + 0 + 1
          omega
        · have e := hvn t' ht' (fun hc => hc.elim (fun h => by omega) c)
          rw [(cd_congr_st _ _ _ e).2.2] at hp2
          have hh := ground_pr_true_st la μ h.1 _ hp2
          rw [(cd_congr_st _ _ _ e).2.1, ground_absv_st]
          have h1 : μ.f t' < μ.f (t' - 1) := hh.2
          have := hfl (t' - 1)
          show la.len - μ.len + 1 ≠ la.len - μ.f t' + 0 + 1
          omega
      · by_cases hb' : b = true
        · right
          intro _ hp2
          obtain ⟨hb1, hb2⟩ := hb hb'
          have e := hvn t' ht' (hnot t' (by omega))
          rw [(cd_congr_st _ _ _ e).2.2] at hp2
          have hh := ground_pr_true_st la μ h.1 _ hp2
          rw [(absv_of_eq2_st (hv2 hb' ht)).1, (cd_congr_st _ _ _ e).2.1, ground_absv_st,
            ground_absv_st]
          have h1 : μ.f t' < μ.f (t' - 1) := hh.2
          have h2 := μ.f_anti (show 2 ≤ t' - 1 by omega)
          show la.len - μ.f 2 + 0 + 1 ≠ la.len - μ.f t' + 0 + 1
          omega
        · left
          exact ⟨hvn 2 ht (hnot2 hb'), hvn t' ht' (hnot t' (by omega))⟩
    · left
      exact ⟨hvn t ht (hnot t h3), hvn t' ht' (hnot t' (by omega))⟩
  · intro t ht i' t' ht' hi' htt'
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · interval_cases t
      · exact absurd htt' (by omega)
      · right
        have : t' = 0 := by omega
        subst this
        rw [(absv_of_eq'_st (hv1 ht)).1, ground_absv_st]
        show la.len - μ.len + 1 < la.len - μ.f 0 + i'.val + 1
        omega
      · by_cases hb' : b = true
        · right
          have : t' = 1 := by omega
          subst this
          obtain ⟨hb1, hb2⟩ := hb hb'
          rw [(absv_of_eq2_st (hv2 hb' ht)).1, ground_absv_st, ground_absv_st]
          show la.len - μ.f 2 + 0 + 1 < la.len - μ.f 1 + i'.val + 1
          omega
        · left
          exact hvn 2 ht (hnot2 hb')
    · left
      exact hvn t ht (hnot t h3)
  · intro h0
    exact (absv_of_eq'_st (hv0 h0)).2
  · intro t ht
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · interval_cases t
      · right
        rw [(absv_of_eq'_st (hv0 ht)).1]
        have e := (lt_f_iff la (la.parts.length - 1) 0).mpr ⟨by omega, part_pos la (by omega)⟩
        omega
      · right
        rw [(absv_of_eq'_st (hv1 ht)).1]
        have e1 := part_pos la (i := μ.parts.length) (by omega)
        have e2 := SP.part_lt la (i := μ.parts.length - 1) (j := μ.parts.length) (by omega)
          (by omega : μ.parts.length < la.len)
        have e := (lt_f_iff la (μ.parts.length - 1) 1).mpr ⟨by omega, by omega⟩
        omega
      · by_cases hb' : b = true
        · left
          exact (absv_of_eq2_st (hv2 hb' ht)).1
        · left
          exact (cd_congr_st _ _ _ (hvn 2 ht (hnot2 hb'))).2.1
    · left
      exact (cd_congr_st _ _ _ (hvn t ht (hnot t h3))).2.1

/-- The weight of `T_x`, `T_{x,y}`. -/
theorem Tii_wt_st (la μ : SP) (h : μ.len ≤ la.len) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (x y b : Bool) (h2 : 2 ≤ μ.part 0) (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ la.len) :
    wtF_st (Tii_st la μ h hμ hlt x y b) (la.len + 1 - q) + (if μ.f 1 = q then 1 else 0) =
      μ.part (q - 1) + (if q = μ.len + 1 then 1 else 0) := by
  have hl : 0 < μ.parts.length := hμ
  have h0 : 0 < μ.parts.get ⟨0, hl⟩ := by rw [← part_eq_get' μ 0 hl]; omega
  have h1 : 1 < μ.parts.get ⟨0, hl⟩ := by rw [← part_eq_get' μ 0 hl]; omega
  have hne : (⟨⟨0, hl⟩, ⟨0, h0⟩⟩ : Cell μ.parts.length (fun i => μ.parts.get i)) ≠
      ⟨⟨0, hl⟩, ⟨1, h1⟩⟩ := by
    intro e
    have := congrArg (fun u : Cell μ.parts.length (fun i => μ.parts.get i) => u.2.val) e
    have this' : (0 : ℕ) = 1 := this
    omega
  have hag : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u ≠ ⟨⟨0, hl⟩, ⟨0, h0⟩⟩ →
      u ≠ ⟨⟨0, hl⟩, ⟨1, h1⟩⟩ →
      (Tii_st la μ h hμ hlt x y b).absv u = (ground_st la μ h).absv u := by
    intro u hu0 hu1
    by_cases hc : u.1.val = 0 ∧ (u.2.val ≤ 1 ∨ (u.2.val = 2 ∧ b = true))
    · obtain ⟨hr, hc | hc⟩ := hc
      · exfalso
        rcases Nat.lt_or_ge u.2.val 1 with hlt' | hge
        · exact hu0 (cell_ext_st _ _ hr (by show u.2.val = 0; omega))
        · exact hu1 (cell_ext_st _ _ hr (by show u.2.val = 1; omega))
      · obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
        have hi0 : i = 0 := hr
        have hs2 : s = 2 := hc.1
        subst hi0
        subst hs2
        exact (absv_of_eq2_st (Tii_2_st la μ h hμ hlt x y b hi hc.2 hs)).1
    · exact (cd_congr_st _ _ u (Tii_else_st la μ h hμ hlt x y b u hc)).2.1
  have key := wt_modify_st (Tii_st la μ h hμ hlt x y b) (ground_st la μ h) _ _ hne hag
    (la.len + 1 - q)
  have e1 : (ground_st la μ h).absv ⟨⟨0, hl⟩, ⟨0, h0⟩⟩ = la.len - μ.len + 1 := by
    have := f_zero_st μ
    show la.len - μ.f 0 + 0 + 1 = la.len - μ.len + 1
    omega
  have e2 : (ground_st la μ h).absv ⟨⟨0, hl⟩, ⟨1, h1⟩⟩ = la.len - μ.f 1 + 1 := rfl
  have e3 : (Tii_st la μ h hμ hlt x y b).absv ⟨⟨0, hl⟩, ⟨0, h0⟩⟩ = la.len - μ.len := by
    rw [(absv_of_eq'_st (Tii_0_st la μ h hμ hlt x y b hl h0)).1]; omega
  have e4 : (Tii_st la μ h hμ hlt x y b).absv ⟨⟨0, hl⟩, ⟨1, h1⟩⟩ = la.len - μ.len + 1 :=
    (absv_of_eq'_st (Tii_1_st la μ h hμ hlt x y b hl h1)).1
  rw [ground_wt_st la μ h q hq1 hq2, e1, e2, e3, e4] at key
  have hf := SP.f_le μ 1
  unfold wtF_st
  split_ifs at key ⊢ <;> omega

/-! #### The arrays of a given weight in case (ii) -/

theorem row_le_st {la μ : SP} {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len}
    (hF : IsBArray la μ F) (i : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i)
    (ht' : t' < μ.parts.get i) (htt : t ≤ t') :
    (F ⟨i, ⟨t, ht⟩⟩).val ≤ (F ⟨i, ⟨t', ht'⟩⟩).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt
  exact row_chain hF i d t ht ht'

/-- Rows forced by `lem_rowsforced` have `F = 0`. -/
theorem zero_rows_st (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : F ∈ EB la μ) (t : ℕ) (ht : t ≤ μ.len)
    (hw : ∀ i, 1 ≤ i → i ≤ t → wtL (arrayRows F) i = μ.part (i - 1)) :
    ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val < t → (F u).val = 0 := by
  intro u hu
  obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
  have hu' : i < t := hu
  have hrow := lem_rowsforced la μ F hF t ht hw (i + 1) (by omega) (by omega)
  rw [show i + 1 - 1 = i by omega] at hrow
  have h1 := arrayRows_getD F i s hi hs
  rw [hrow, getD_replicate_eb _ _ _ (by rw [part_eq_get' μ i hi]; exact hs)] at h1
  show (F ⟨⟨i, hi⟩, ⟨s, hs⟩⟩).val = 0
  omega

/-- If the rows above row `r` are forced and `S` has `μ_r - 1` entries `r` (1-based), they fill
  the first `μ_r - 1` cells of row `r`. -/
theorem row_prefix_st (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hB : IsBArray la μ F) (r : ℕ)
    (hr : r < μ.parts.length) (hz : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val < r → (F u).val = 0)
    (hm : 2 ≤ μ.part r) (hw : wtL (arrayRows F) (r + 1) = μ.part r - 1) :
    ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val = r → u.2.val + 1 < μ.part r → (F u).val = 0 := by
  have hm' : μ.part r = μ.parts.get ⟨r, hr⟩ := part_eq_get' μ r hr
  have hs2 : μ.part r - 2 < μ.parts.get ⟨r, hr⟩ := by omega
  have key : (F ⟨⟨r, hr⟩, ⟨μ.part r - 2, hs2⟩⟩).val = 0 := by
    by_contra hne
    have hZ : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val + 1 + (F u).val = r + 1 →
        u.1.val = r ∧ u.2.val < μ.part r - 2 := by
      intro u hu
      have hir : u.1.val = r := by
        by_contra hc
        have := hz u (by omega)
        omega
      refine ⟨hir, ?_⟩
      by_contra hc
      obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
      have hir' : i = r := hir
      subst hir'
      have hu' : i + 1 + (F ⟨⟨i, hi⟩, ⟨s, hs⟩⟩).val = i + 1 := hu
      have hc' : ¬ s < μ.part i - 2 := hc
      have := row_le_st hB ⟨i, hi⟩ (μ.part i - 2) s hs2 hs (by omega)
      omega
    rw [wtL_arrayRows_card] at hw
    have hle : (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) => u.1.val + 1 + (F u).val = r + 1).card ≤
        (Finset.range (μ.part r - 2)).card := by
      apply Finset.card_le_card_of_injOn (fun u => u.2.val)
      · intro u hu
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (hZ u (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2).2)
      · intro u hu v hv huv
        exact cell_ext_st u v (by
          rw [(hZ u (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2).1,
            (hZ v (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2).1]) huv
    rw [Finset.card_range] at hle
    omega
  intro u hu1 hu2
  obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := u
  have hi' : i = r := hu1
  subst hi'
  have hu2' : s + 1 < μ.part i := hu2
  have := row_le_st hB ⟨i, hi⟩ s (μ.part i - 2) hs hs2 (by omega)
  show (F ⟨⟨i, hi⟩, ⟨s, hs⟩⟩).val = 0
  omega

/-- Subcase `μ_ℓ ≥ 2`: the weight `(μ_1, …, μ_{ℓ-1}, μ_ℓ - 1, 1, 0, …)` determines `S`. -/
theorem SA_st (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (hl : 0 < μ.parts.length) (hm : 2 ≤ μ.part (μ.parts.length - 1))
    (hw1 : ∀ i, 1 ≤ i → i + 1 ≤ μ.parts.length → wtL (arrayRows F) i = μ.part (i - 1))
    (hw2 : wtL (arrayRows F) μ.parts.length = μ.part (μ.parts.length - 1) - 1)
    (hw3 : wtL (arrayRows F) (μ.parts.length + 1) = 1) :
    ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), (F u).val =
      if u.1.val + 1 = μ.parts.length ∧ u.2.val + 1 = μ.part (μ.parts.length - 1)
        then 1 else 0 := by
  have hB : IsBArray la μ F := by simpa [EB] using hF
  have hz := zero_rows_st la μ F hF (μ.parts.length - 1) (by unfold SP.len; omega)
    (fun i h1 h2 => hw1 i h1 (by omega))
  have hp := row_prefix_st la μ F hB (μ.parts.length - 1) (by omega) hz hm
    (by rw [show μ.parts.length - 1 + 1 = μ.parts.length by omega]; exact hw2)
  rw [wtL_arrayRows_card] at hw3
  have hpos := Nat.one_pos
  rw [← hw3] at hpos
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos
  have hu0' : u0.1.val + 1 + (F u0).val = μ.parts.length + 1 := (Finset.mem_filter.mp hu0).2
  have hlt0 := cell_lt_part_st μ u0
  have h01 : u0.1.val + 1 = μ.parts.length := by
    by_contra hc
    have := hz u0 (by have := u0.1.isLt; omega)
    have := u0.1.isLt
    omega
  have h02 : u0.2.val + 1 = μ.part (μ.parts.length - 1) := by
    by_contra hc
    rw [show u0.1.val = μ.parts.length - 1 by omega] at hlt0
    have := hp u0 (by omega) (by omega)
    omega
  intro u
  have hltu := cell_lt_part_st μ u
  split_ifs with hc
  · rw [cell_ext_st u u0 (by omega) (by omega)]
    omega
  · by_cases h1 : u.1.val + 1 = μ.parts.length
    · rw [show u.1.val = μ.parts.length - 1 by omega] at hltu
      exact hp u (by omega) (by omega)
    · exact hz u (by have := u.1.isLt; omega)

/-- Subcase `μ_ℓ = 1`: the weight `(μ_1, …, μ_{ℓ-2}, μ_{ℓ-1} - 1, 1, 1, 0, …)` determines `S` up
  to the entry of the cell `c = (ℓ, ℓ)`, which is `ℓ` or `ℓ + 1`, and is `ℓ + 1` if
  `μ_{ℓ-1} = 2`. -/
theorem SB_st (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (hl2 : 2 ≤ μ.parts.length) (hm1 : μ.part (μ.parts.length - 1) = 1)
    (hm : 2 ≤ μ.part (μ.parts.length - 2))
    (hw1 : ∀ i, 1 ≤ i → i + 2 ≤ μ.parts.length → wtL (arrayRows F) i = μ.part (i - 1))
    (hw2 : wtL (arrayRows F) (μ.parts.length - 1) = μ.part (μ.parts.length - 2) - 1)
    (hw3 : wtL (arrayRows F) μ.parts.length = 1)
    (hw4 : wtL (arrayRows F) (μ.parts.length + 1) = 1)
    (c : Cell μ.parts.length (fun i => μ.parts.get i)) (hc : c.1.val + 1 = μ.parts.length) :
    (F c).val ≤ 1 ∧ (μ.part (μ.parts.length - 2) = 2 → (F c).val = 1) ∧
    ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), (F u).val = if u.1.val + 1 = μ.parts.length then (F c).val
      else if u.1.val + 2 = μ.parts.length ∧ u.2.val + 1 = μ.part (μ.parts.length - 2)
        then 2 - (F c).val else 0 := by
  have hB : IsBArray la μ F := by simpa [EB] using hF
  have hz := zero_rows_st la μ F hF (μ.parts.length - 2) (by unfold SP.len; omega)
    (fun i h1 h2 => hw1 i h1 (by omega))
  have hp := row_prefix_st la μ F hB (μ.parts.length - 2) (by omega) hz hm
    (by rw [show μ.parts.length - 2 + 1 = μ.parts.length - 1 by omega]; exact hw2)
  have hcell : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val + 1 = μ.parts.length → u = c := by
    intro u hu
    have a1 := cell_lt_part_st μ u
    have a2 := cell_lt_part_st μ c
    rw [show u.1.val = μ.parts.length - 1 by omega, hm1] at a1
    rw [show c.1.val = μ.parts.length - 1 by omega, hm1] at a2
    exact cell_ext_st u c (by omega) (by omega)
  have hdd : ∀ u v : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val + 2 = μ.parts.length →
      u.2.val + 1 = μ.part (μ.parts.length - 2) → v.1.val + 2 = μ.parts.length →
      v.2.val + 1 = μ.part (μ.parts.length - 2) → u = v :=
    fun u v a b c d => cell_ext_st u v (by omega) (by omega)
  have hval : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), (F u).val ≠ 0 → u.1.val + 1 = μ.parts.length ∨
      (u.1.val + 2 = μ.parts.length ∧ u.2.val + 1 = μ.part (μ.parts.length - 2)) := by
    intro u hne
    by_contra hcon
    have hi := u.1.isLt
    have hlt := cell_lt_part_st μ u
    by_cases h1 : u.1.val + 2 = μ.parts.length
    · rw [show u.1.val = μ.parts.length - 2 by omega] at hlt
      exact hne (hp u (by omega) (by omega))
    · exact hne (hz u (by omega))
  rw [wtL_arrayRows_card] at hw3 hw4
  have hpos3 := Nat.one_pos
  rw [← hw3] at hpos3
  have hpos4 := Nat.one_pos
  rw [← hw4] at hpos4
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp hpos3
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp hpos4
  have hu1' : u1.1.val + 1 + (F u1).val = μ.parts.length := (Finset.mem_filter.mp hu1).2
  have hu2' : u2.1.val + 1 + (F u2).val = μ.parts.length + 1 := (Finset.mem_filter.mp hu2).2
  have A1 : (F c).val = 0 ∨ (u1.1.val + 2 = μ.parts.length ∧
      u1.2.val + 1 = μ.part (μ.parts.length - 2) ∧ (F u1).val = 1) := by
    by_cases h0 : (F u1).val = 0
    · left
      have := hcell u1 (by omega)
      rw [← this]
      exact h0
    · right
      rcases hval u1 h0 with h | h
      · exfalso; omega
      · exact ⟨h.1, h.2, by omega⟩
  have A2 : (F c).val = 1 ∨ (u2.1.val + 2 = μ.parts.length ∧
      u2.2.val + 1 = μ.part (μ.parts.length - 2) ∧ (F u2).val = 2) := by
    have hi := u2.1.isLt
    rcases hval u2 (by omega) with h | h
    · left
      have := hcell u2 h
      rw [← this]
      omega
    · right
      exact ⟨h.1, h.2, by omega⟩
  obtain ⟨d, hd1, hd2, hd3, hd4⟩ : ∃ d : Cell μ.parts.length (fun i => μ.parts.get i), d.1.val + 2 = μ.parts.length ∧
      d.2.val + 1 = μ.part (μ.parts.length - 2) ∧ (F d).val + (F c).val = 2 ∧
      (F c).val ≤ 1 := by
    rcases A1 with a | ⟨a1, a2, a3⟩ <;> rcases A2 with b | ⟨b1, b2, b3⟩
    · exfalso; omega
    · exact ⟨u2, b1, b2, by omega, by omega⟩
    · exact ⟨u1, a1, a2, by omega, by omega⟩
    · exfalso
      have := hdd u1 u2 a1 a2 b1 b2
      rw [this] at a3
      omega
  refine ⟨hd4, ?_, ?_⟩
  · intro hm2
    have a2 := cell_lt_part_st μ c
    rw [show c.1.val = μ.parts.length - 1 by omega, hm1] at a2
    have hcol := hB.col_mono d.1 c.1 d.2.val c.2.val d.2.isLt c.2.isLt (by omega) (by omega)
    have hcol' : (F d).val ≤ (F c).val := hcol
    omega
  · intro u
    split_ifs with h1 h2
    · rw [hcell u h1]
    · rw [hdd u d h2.1 h2.2 hd1 hd2]
      omega
    · by_contra hne
      rcases hval u hne with h | h
      · exact h1 h
      · exact h2 h

/-- Case (ii), arrays: for a suitable `b`, at most one array (`b = false`), resp. at most two
  (`b = true`), has the reversed weight of `T_x`, resp. `T_{x,y}`. -/
theorem Sii_st (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (h2 : 2 ≤ μ.part 0) :
    ∃ b : Bool, (b = true → μ.f 1 + 1 = μ.len ∧ μ.f 2 + 1 = μ.len ∧ 3 ≤ μ.part 0) ∧
      ∀ s : Finset (Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len),
        (∀ F ∈ s, F ∈ EB la μ ∧ ∀ k, 1 ≤ k → k ≤ la.len → wtL (arrayRows F) k =
          wtF_st (Tii_st la μ h.1 hμ hlt false false b) (la.len + 1 - k)) →
        s.card < (if b = true then 4 else 2) := by
  have hl : 0 < μ.parts.length := hμ
  have hlen : μ.len = μ.parts.length := rfl
  have hfl : ∀ c, μ.f c ≤ μ.len := fun c => SP.f_le μ c
  have hW := fun (b : Bool) (q : ℕ) => Tii_wt_st la μ h.1 hμ hlt false false b h2 q
  have hmpos := part_pos μ (i := μ.parts.length - 1) (by omega)
  have hzero : μ.part μ.parts.length = 0 := part_eq_zero_st μ _ (le_refl _)
  by_cases hm : 2 ≤ μ.part (μ.parts.length - 1)
  · have hf1 : μ.f 1 = μ.len := by
      have := (lt_f_iff μ (μ.parts.length - 1) 1).mpr ⟨by omega, by omega⟩
      have := hfl 1
      omega
    refine ⟨false, fun hh => absurd hh (by decide), fun s hs => ?_⟩
    have hF : ∀ F ∈ s, ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), (F u).val =
        if u.1.val + 1 = μ.parts.length ∧ u.2.val + 1 = μ.part (μ.parts.length - 1)
          then 1 else 0 := by
      intro F hFs
      obtain ⟨hFB, hw⟩ := hs F hFs
      apply SA_st la μ F hFB hl hm
      · intro i hi1 hi2
        have e := hW false i hi1 (by omega)
        rw [hw i hi1 (by omega)]
        split_ifs at e <;> omega
      · have e := hW false μ.parts.length (by omega) (by omega)
        rw [hw _ (by omega) (by omega)]
        split_ifs at e <;> omega
      · have e := hW false (μ.parts.length + 1) (by omega) (by omega)
        rw [hw _ (by omega) (by omega)]
        rw [show μ.parts.length + 1 - 1 = μ.parts.length by omega, hzero] at e
        split_ifs at e <;> omega
    have hc1 : s.card ≤ 1 := Finset.card_le_one.mpr (fun F1 h1 F2 h2 => by
      funext u
      apply Fin.ext
      rw [hF F1 h1 u, hF F2 h2 u])
    exact lt_of_le_of_lt hc1 (by decide)
  · have hm1 : μ.part (μ.parts.length - 1) = 1 := by omega
    have hl2 : 2 ≤ μ.parts.length := by
      by_contra hc
      rw [show μ.parts.length - 1 = 0 by omega] at hm1
      omega
    have hm' : 2 ≤ μ.part (μ.parts.length - 2) := by
      have := SP.part_lt μ (i := μ.parts.length - 2) (j := μ.parts.length - 1) (by omega)
        (by rw [hlen]; omega)
      omega
    have hf1 : μ.f 1 + 1 = μ.len := by
      have a := (lt_f_iff μ (μ.parts.length - 2) 1).mpr ⟨by omega, by omega⟩
      have b := lt_f_iff μ (μ.parts.length - 1) 1
      have := hfl 1
      by_contra hc
      have := b.mp (by omega)
      omega
    have hl1 : μ.parts.length - 1 < μ.parts.length := by omega
    have hc0 : 0 < μ.parts.get ⟨μ.parts.length - 1, hl1⟩ := by
      rw [← part_eq_get' μ _ hl1]; omega
    obtain ⟨c, hc⟩ : ∃ c : Cell μ.parts.length (fun i => μ.parts.get i), c.1.val + 1 = μ.parts.length :=
      ⟨⟨⟨μ.parts.length - 1, hl1⟩, ⟨0, hc0⟩⟩, by show μ.parts.length - 1 + 1 = μ.parts.length; omega⟩
    have hWF : ∀ (b : Bool) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len),
        (∀ k, 1 ≤ k → k ≤ la.len → wtL (arrayRows F) k =
          wtF_st (Tii_st la μ h.1 hμ hlt false false b) (la.len + 1 - k)) →
        (∀ i, 1 ≤ i → i + 2 ≤ μ.parts.length → wtL (arrayRows F) i = μ.part (i - 1)) ∧
        wtL (arrayRows F) (μ.parts.length - 1) = μ.part (μ.parts.length - 2) - 1 ∧
        wtL (arrayRows F) μ.parts.length = 1 ∧ wtL (arrayRows F) (μ.parts.length + 1) = 1 := by
      intro b F hw
      refine ⟨fun i hi1 hi2 => ?_, ?_, ?_, ?_⟩
      · have e := hW b i hi1 (by omega)
        rw [hw i hi1 (by omega)]
        split_ifs at e <;> omega
      · have e := hW b (μ.parts.length - 1) (by omega) (by omega)
        rw [hw _ (by omega) (by omega)]
        rw [show μ.parts.length - 1 - 1 = μ.parts.length - 2 by omega] at e
        split_ifs at e <;> omega
      · have e := hW b μ.parts.length (by omega) (by omega)
        rw [hw _ (by omega) (by omega)]
        rw [hm1] at e
        split_ifs at e <;> omega
      · have e := hW b (μ.parts.length + 1) (by omega) (by omega)
        rw [hw _ (by omega) (by omega)]
        rw [show μ.parts.length + 1 - 1 = μ.parts.length by omega, hzero] at e
        split_ifs at e <;> omega
    by_cases hm3 : 3 ≤ μ.part (μ.parts.length - 2)
    · refine ⟨true, fun _ => ⟨hf1, ?_, ?_⟩, fun s hs => ?_⟩
      · have a := (lt_f_iff μ (μ.parts.length - 2) 2).mpr ⟨by omega, by omega⟩
        have b := lt_f_iff μ (μ.parts.length - 1) 2
        have := hfl 2
        by_contra hc'
        have := b.mp (by omega)
        omega
      · have := part_gap μ (k := 0) (i := μ.parts.length - 2) (by omega) (by omega)
        omega
      · have hc2 : s.card ≤ (Finset.range 2).card := by
          apply Finset.card_le_card_of_injOn (fun F => (F c).val)
          · intro F hFs
            obtain ⟨hFB, hw⟩ := hs F (Finset.mem_coe.mp hFs)
            obtain ⟨w1, w2, w3, w4⟩ := hWF true F hw
            have := (SB_st la μ F hFB hl2 hm1 hm' w1 w2 w3 w4 c hc).1
            apply Finset.mem_coe.mpr
            apply Finset.mem_range.mpr
            show (F c).val < 2
            omega
          · intro F1 h1 F2 h2' heq
            obtain ⟨hFB1, hw1⟩ := hs F1 (Finset.mem_coe.mp h1)
            obtain ⟨hFB2, hw2⟩ := hs F2 (Finset.mem_coe.mp h2')
            obtain ⟨w1, w2, w3, w4⟩ := hWF true F1 hw1
            obtain ⟨v1, v2, v3, v4⟩ := hWF true F2 hw2
            have e1 := (SB_st la μ F1 hFB1 hl2 hm1 hm' w1 w2 w3 w4 c hc).2.2
            have e2 := (SB_st la μ F2 hFB2 hl2 hm1 hm' v1 v2 v3 v4 c hc).2.2
            have heq' : (F1 c).val = (F2 c).val := heq
            funext u
            apply Fin.ext
            rw [e1 u, e2 u, heq']
        rw [Finset.card_range] at hc2
        exact lt_of_le_of_lt hc2 (by decide)
    · refine ⟨false, fun hh => absurd hh (by decide), fun s hs => ?_⟩
      have hc1 : s.card ≤ 1 := Finset.card_le_one.mpr (fun F1 h1 F2 h2' => by
        obtain ⟨hFB1, hw1⟩ := hs F1 h1
        obtain ⟨hFB2, hw2⟩ := hs F2 h2'
        obtain ⟨w1, w2, w3, w4⟩ := hWF false F1 hw1
        obtain ⟨v1, v2, v3, v4⟩ := hWF false F2 hw2
        have e1 := (SB_st la μ F1 hFB1 hl2 hm1 hm' w1 w2 w3 w4 c hc).2
        have e2 := (SB_st la μ F2 hFB2 hl2 hm1 hm' v1 v2 v3 v4 c hc).2
        have k1 := e1.1 (by omega)
        have k2 := e2.1 (by omega)
        funext u
        apply Fin.ext
        rw [e1.2 u, e2.2 u, k1, k2])
      exact lt_of_le_of_lt hc1 (by decide)

/-- Case (ii), tableaux: `T_x` (two of them), resp. `T_{x,y}` (four), lie in `SOOT(λ/μ)` and have
  the same weight. -/
theorem Tii_card_st (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) (hlt : μ.len < la.len)
    (h2 : 2 ≤ μ.part 0) (b : Bool)
    (hb : b = true → μ.f 1 + 1 = μ.len ∧ μ.f 2 + 1 = μ.len ∧ 3 ≤ μ.part 0)
    (s : Finset (Filling la.len μ.parts.length (fun i => μ.parts.get i)))
    (hs : ∀ T : Filling la.len μ.parts.length (fun i => μ.parts.get i),
      (T ∈ SP.SOOTL la μ.parts ∧ ∀ k, 1 ≤ k → k ≤ la.len →
        wtF_st T k = wtF_st (Tii_st la μ h.1 hμ hlt false false b)
          (la.len + 1 - (la.len + 1 - k))) → T ∈ s) :
    (if b = true then 4 else 2) ≤ s.card := by
  have hl : 0 < μ.parts.length := hμ
  have h1 : 1 < μ.parts.get ⟨0, hl⟩ := by rw [← part_eq_get' μ 0 hl]; omega
  have hcard : (if b = true then 4 else 2) =
      ((univ : Finset (Bool × Bool)).filter fun xy => xy.2 = false ∨ b = true).card := by
    cases b <;> decide
  rw [hcard]
  apply Finset.card_le_card_of_injOn (fun xy => Tii_st la μ h.1 hμ hlt xy.1 xy.2 b)
  · intro xy _
    apply Finset.mem_coe.mpr
    show Tii_st la μ h.1 hμ hlt xy.1 xy.2 b ∈ s
    apply hs
    refine ⟨Tii_soot_st la μ h hμ hlt xy.1 xy.2 b (fun hb' => ⟨(hb hb').1, (hb hb').2.1⟩),
      fun k hk1 hk2 => ?_⟩
    have e1 := Tii_wt_st la μ h.1 hμ hlt xy.1 xy.2 b h2 (la.len + 1 - k) (by omega) (by omega)
    have e2 := Tii_wt_st la μ h.1 hμ hlt false false b h2 (la.len + 1 - k) (by omega) (by omega)
    rw [show la.len + 1 - (la.len + 1 - k) = k by omega] at e1
    omega
  · intro xy1 hx1 xy2 hx2 heq
    have heq' : Tii_st la μ h.1 hμ hlt xy1.1 xy1.2 b = Tii_st la μ h.1 hμ hlt xy2.1 xy2.2 b :=
      heq
    have hx : xy1.1 = xy2.1 := by
      have := congrFun heq' ⟨⟨0, hl⟩, ⟨1, h1⟩⟩
      rw [Tii_1_st, Tii_1_st] at this
      exact (Prod.mk.inj this).2
    have hy : xy1.2 = xy2.2 := by
      by_cases hb' : b = true
      · have h3 : 2 < μ.parts.get ⟨0, hl⟩ := by
          rw [← part_eq_get' μ 0 hl]
          have := (hb hb').2.2
          omega
        have := congrFun heq' ⟨⟨0, hl⟩, ⟨2, h3⟩⟩
        rw [Tii_2_st la μ h.1 hμ hlt _ _ b hl hb' h3, Tii_2_st la μ h.1 hμ hlt _ _ b hl hb' h3]
          at this
        exact (Prod.mk.inj this).2
      · have a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx1)).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx2)).2
        rcases a1 with a1 | a1
        · rcases a2 with a2 | a2
          · rw [a1, a2]
          · exact absurd a2 hb'
        · exact absurd a1 hb'
    exact Prod.ext hx hy

/-- **Theorem (thm:strict).** Strict inequality `|E^B| < |SOOT|` in cases (i), (ii). -/
theorem thm_strict (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len)
    (hcase : (μ.len = la.len ∧ 2 ≤ la.len ∧ ∃ i, 1 ≤ i ∧ i < la.len ∧ μ.part i < la.part i) ∨
      (μ.len < la.len ∧ 2 ≤ μ.part 0)) :
    (EB la μ).card < SP.sootCard la μ := by
  have hl : 0 < μ.parts.length := hμ
  have hlen1 : μ.len = μ.parts.length := rfl
  have hsub : μ.len ≤ la.len := h.1
  have hn : 0 < la.len := by omega
  rcases hcase with ⟨hlen, hn2, i, hi1, hi2, hi3⟩ | ⟨hlt, hm2⟩
  · -- Case (i)
    obtain ⟨p, hp2, hpn, hq, hlt⟩ : ∃ p, 2 ≤ p ∧ p ≤ la.len ∧
        (∀ q, p < q → q ≤ la.len → la.part (q - 1) = μ.part (q - 1)) ∧
        μ.part (p - 1) < la.part (p - 1) := by
      classical
      have hs := Nat.findGreatest_spec (P := fun m => μ.part m < la.part m) (m := i)
        (n := la.len - 1) (by omega) hi3
      have hg := Nat.le_findGreatest (P := fun m => μ.part m < la.part m) (m := i)
        (n := la.len - 1) (by omega) hi3
      have hb := Nat.findGreatest_le (P := fun m => μ.part m < la.part m) (la.len - 1)
      refine ⟨Nat.findGreatest (fun m => μ.part m < la.part m) (la.len - 1) + 1, by omega,
        by omega, fun q hq1 hq2 => ?_, by rw [Nat.add_sub_cancel]; exact hs⟩
      have hng : ¬ μ.part (q - 1) < la.part (q - 1) :=
        Nat.findGreatest_is_greatest (P := fun m => μ.part m < la.part m) (k := q - 1)
          (n := la.len - 1) (by omega) (by omega)
      have h1 := h.2 (q - 1)
      omega
    have hp1 : 1 ≤ p := by omega
    have hpl : p ≤ μ.parts.length := by omega
    have hJ1 : min (μ.part 0) (la.part (p - 1)) ≤ la.part (p - 1) := Nat.min_le_right _ _
    have hJ2 : min (μ.part 0) (la.part (p - 1)) ≤ μ.part 0 := Nat.min_le_left _ _
    obtain ⟨T, hT, hW⟩ : ∃ T : Filling la.len μ.parts.length (fun i => μ.parts.get i),
        T ∈ SP.SOOTL la μ.parts ∧ min (μ.part 0) (la.part (p - 1)) ≤
          (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) => T.absv u = la.len + 1 - p).card :=
      ⟨_, Ti_soot_st la μ h p _ hp1 hn hpl hJ1, Ti_wt_st la μ h p _ hp1 hn hpl hJ2⟩
    refine weightclass_strict_eb la μ h
      ⟨fun q => (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) => T.absv u = la.len + 1 - q).card, ?_⟩
    apply lt_of_le_of_lt (b := 0)
    · apply Nat.le_of_eq
      by_contra hne
      obtain ⟨F, hF'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hF, hw⟩ := (mem_filter_st _ _ _ _).mp hF'
      have h1 : wtL (arrayRows F) p =
          (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) => T.absv u = la.len + 1 - p).card := hw p hp1 hpn
      have h2 := (lem_eqlen la μ h hlen F hF).2.2 p hp2 hpn hq hlt
      have h3 := part_pos μ (i := p - 1) (by omega)
      have h4 := part_gap μ (k := 0) (i := p - 1) (by omega) (by omega)
      omega
    · apply Finset.card_pos.mpr
      refine ⟨T, (mem_filter_st _ _ _ _).mpr ⟨hT, fun k hk1 hk2 => ?_⟩⟩
      show _ = (univ.filter fun u : Cell μ.parts.length (fun i => μ.parts.get i) => T.absv u = la.len + 1 - (la.len + 1 - k)).card
      rw [show la.len + 1 - (la.len + 1 - k) = k by omega]
  · -- Case (ii)
    obtain ⟨b, hb, hS⟩ := Sii_st la μ h hμ hlt hm2
    refine weightclass_strict_eb la μ h
      ⟨fun q => wtF_st (Tii_st la μ h.1 hμ hlt false false b) (la.len + 1 - q), ?_⟩
    exact lt_of_lt_of_le (hS _ (fun F hF => (mem_filter_st _ _ _ _).mp hF))
      (Tii_card_st la μ h hμ hlt hm2 b hb _ (fun T hT => (mem_filter_st _ _ _ _).mpr hT))

/-- The ground state `F = 0` lies in `E^B(λ/μ)`. -/
theorem ground_mem_EB_eb (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    (fun _ => ⟨0, lt_of_lt_of_le hμ h.1⟩ :
      Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) ∈ EB la μ := by
  simp only [EB, mem_filter, mem_univ, true_and]
  refine ⟨fun i t ht => le_refl _, fun i i' t t' ht ht' _ _ => le_refl _, fun u => ?_⟩
  have h1 : u.1.val < la.len := lt_of_lt_of_le u.1.isLt h.1
  have h2 := h.2 u.1.val
  have h3 : u.2.val < μ.parts.get u.1 := u.2.isLt
  rw [← PhiElem.part_eq_get μ u.1] at h3
  exact ⟨by simpa using h1, by simp only [add_zero]; omega⟩

/-- For `μ = (1)` every element of `SOOT` comes from an array. -/
theorem soot_le_EB_one_eb (la μ : SP) (h1 : μ.parts = [1]) :
    SP.sootCard la μ ≤ (EB la μ).card := by
  unfold SP.sootCard
  have hlen : μ.parts.length = 1 := by rw [h1]; rfl
  have hall : ∀ x ∈ μ.parts, x = 1 := by rw [h1]; simp
  have hget : ∀ i : Fin μ.parts.length, μ.parts.get i = 1 := fun i => hall _ (List.get_mem _ _)
  have hcell : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i), u.1.val = 0 ∧ u.2.val = 0 := by
    intro u
    have a := u.1.isLt
    have b : u.2.val < μ.parts.get u.1 := u.2.isLt
    rw [hget] at b
    exact ⟨by omega, by omega⟩
  apply Finset.card_le_card_of_injOn (fun T u => (T u).1)
  · intro T hT
    simp only [EB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨fun i t ht => ?_, fun i i' t t' ht ht' hi _ => ?_, fun u => ?_⟩
    · exfalso; rw [hget] at ht; omega
    · exfalso; have := i.isLt; have := i'.isLt; omega
    · obtain ⟨a, b⟩ := hcell u
      have hF := (T u).1.isLt
      have hp := PhiElem.part_pos la (i := u.1.val + (T u).1.val) (by unfold SP.len at hF; omega)
      exact ⟨by omega, by omega⟩
  · intro T1 hT1 T2 hT2 hEq
    have hM1 : IsMSTP T1 := by
      have := Finset.mem_of_mem_filter _ hT1
      simpa [MSTP] using this
    have hM2 : IsMSTP T2 := by
      have := Finset.mem_of_mem_filter _ hT2
      simpa [MSTP] using this
    funext u
    obtain ⟨i, t⟩ := u
    have hpos0 : 0 < μ.parts.get i := by rw [hget]; omega
    have ht0 : t = ⟨0, hpos0⟩ := Fin.ext (hcell ⟨i, t⟩).2
    subst ht0
    apply Prod.ext
    · exact congrFun hEq _
    · exact (hM1.diag i hpos0).trans (hM2.diag i hpos0).symm

theorem parts_eq_one_eb (μ : SP) (hμ : 0 < μ.len) (h : μ.part 0 ≤ 1) : μ.parts = [1] := by
  obtain ⟨a, rest, hpr⟩ : ∃ a rest, μ.parts = a :: rest := by
    cases hp : μ.parts with
    | nil => unfold SP.len at hμ; rw [hp] at hμ; simp at hμ
    | cons a r => exact ⟨a, r, rfl⟩
  have ha : μ.part 0 = a := by simp [SP.part, hpr]
  have hpa := μ.pos a (by rw [hpr]; simp)
  have hstr := μ.strict
  rw [hpr, List.pairwise_cons] at hstr
  cases rest with
  | nil => rw [hpr]; have : a = 1 := by omega
           rw [this]
  | cons b r =>
    have := hstr.1 b (by simp)
    have := μ.pos b (by rw [hpr]; simp)
    omega

/-- **Theorem (thm:equality).** The equality cases of `|E^B| ≤ |SOOT|`. -/
theorem thm_equality (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    ((EB la μ).card = SP.sootCard la μ ↔ μ.parts = [1] ∨ SP.sootCard la μ = 1) ∧
      ((EB la μ).card = SP.sootCard la μ ↔
        μ.parts = [1] ∨ (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i)) ∧
      (SP.sootCard la μ = 1 ↔
        μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
  have hle := (thm_EBSOOT la μ h).2
  have hpos : 1 ≤ (EB la μ).card := Finset.card_pos.mpr ⟨_, ground_mem_EB_eb la μ h hμ⟩
  have hC1 : (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) →
      SP.sootCard la μ = 1 := fun hc => prop_soot1 la μ h hc.1 hc.2
  have hone : μ.parts = [1] → (EB la μ).card = SP.sootCard la μ :=
    fun h1 => le_antisymm hle (soot_le_EB_one_eb la μ h1)
  have hone' : μ.parts = [1] → SP.sootCard la μ = la.len := fun h1 => by
    have := congrArg (fun l => (SP.SOOTL la l).card) h1
    simp only [prop_tworow_R1] at this
    exact this
  have hstrict : ¬ (μ.parts = [1]) →
      ¬ (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) →
      (EB la μ).card < SP.sootCard la μ := by
    intro h1 hc
    apply thm_strict la μ h hμ
    by_cases hlen : μ.len = la.len
    · left
      have hex : ∃ i, 1 ≤ i ∧ i < la.len ∧ la.part i ≠ μ.part i := by
        by_contra hcon
        apply hc
        refine ⟨hlen, fun i hi1 hi2 => ?_⟩
        by_contra hne
        exact hcon ⟨i, hi1, hi2, hne⟩
      obtain ⟨i, hi1, hi2, hne⟩ := hex
      exact ⟨hlen, by omega, i, hi1, hi2, lt_of_le_of_ne (h.2 i) (Ne.symm hne)⟩
    · right
      refine ⟨lt_of_le_of_ne h.1 hlen, ?_⟩
      by_contra hcon
      exact h1 (parts_eq_one_eb μ hμ (by omega))
  have h2 : (EB la μ).card = SP.sootCard la μ ↔
      μ.parts = [1] ∨ (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
    constructor
    · intro he
      by_contra hcon
      have := hstrict (fun h1 => hcon (Or.inl h1)) (fun hc => hcon (Or.inr hc))
      omega
    · rintro (h1 | hc)
      · exact hone h1
      · have := hC1 hc; omega
  have h3 : SP.sootCard la μ = 1 ↔
      (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
    constructor
    · intro hs
      rcases h2.mp (by omega) with h1 | hc
      · have hl := hone' h1
        have hm : μ.len = 1 := by unfold SP.len; rw [h1]; rfl
        exact ⟨by omega, fun i hi1 hi2 => by omega⟩
      · exact hc
    · exact hC1
  exact ⟨by rw [h2, h3], h2, h3⟩

/-! ## The complement of `Φ(E^B)` -/

/-- The blocks `B_i` of a word of length `|μ|`: `b^{(i)}_t` is letter `M_{i-1} + t` (1-based). -/
def blk (μ : List ℕ) (u : List ℕ) (i t : ℕ) : ℕ := u.getD (partialSum μ i + t - 1) 0

/-- Conditions (i)–(iii) of Proposition (prop:complement) (rows `i` 0-based, `t` 1-based). -/
def ComplementConds (la μ : SP) (u : List ℕ) : Prop :=
  (∀ i < μ.len, ∀ t, 1 ≤ t → t < μ.part i → blk μ.parts u i t ≤ blk μ.parts u i (t + 1)) ∧
  (∀ i, i + 1 < μ.len → ∀ t, 1 ≤ t → t ≤ μ.part (i + 1) →
    blk μ.parts u (i + 1) t < blk μ.parts u i (t + μ.part i - μ.part (i + 1) - 1)) ∧
  (∀ i < μ.len, ∀ t, 1 ≤ t → t ≤ μ.part i →
    μ.part i - t < la.part (la.len - blk μ.parts u i t))

/-! ### CITED BLOCK (mixed insertion; phi-evac session) — literature facts used by
  `umix_exists` and `prop_complement`. Each is `sorry` until formalized. -/

/-- A standard shifted tableau of shape `μ`, as rows of labels `1..|μ|`: rows increase, columns
  increase (the cell below `(i, t+1)` is `(i+1, t)`). -/
def IsStdShifted_ev (μ : List ℕ) (Q : OTab) : Prop :=
  shapeOf Q = μ ∧ Q.flatten.Perm (List.range' 1 μ.sum) ∧
  (∀ i t, t + 1 < (Q.getD i []).length →
    (Q.getD i []).getD t 0 < (Q.getD i []).getD (t + 1) 0) ∧
  (∀ i t, t < (Q.getD (i + 1) []).length →
    (Q.getD i []).getD (t + 1) 0 < (Q.getD (i + 1) []).getD t 0)

/-- **Cited** — Haiman, loc. cit.; Serrano, loc. cit. (as quoted in Remark (rem:gap) of the
  note): semistandard shifted mixed insertion is a bijection from words over `[n]` onto pairs
  `(P, Q)` with `P ∈ MST_P(μ, n)` and `Q` a standard shifted tableau of shape `μ`. This is the
  surjectivity half. -/
theorem haiman_serrano_mixed_surjective_cited (n : ℕ) (μ : SP) (T : STab)
    (hT : InMSTP n μ.parts T) (Q : OTab) (hQ : IsStdShifted_ev μ.parts Q) :
    ∃ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ n) ∧ Pmix u = T ∧ Qmix u = Q := by
  sorry

/-! ### End of CITED BLOCK (mixed insertion) -/

namespace MixEv

theorem ss_getD_ev (μ : List ℕ) (i : ℕ) (hi : i < μ.length) :
    (superstandard μ).getD i [] =
      (List.range (μ.getD i 0)).map fun t => partialSum μ i + t + 1 := by
  simp [superstandard, List.getD_eq_getElem?_getD, hi]

theorem ss_getD_none_ev (μ : List ℕ) (i : ℕ) (hi : μ.length ≤ i) :
    (superstandard μ).getD i [] = [] := by
  simp [superstandard, List.getD_eq_getElem?_getD, hi]

theorem partialSum_succ_ev (μ : List ℕ) (i : ℕ) (hi : i < μ.length) :
    partialSum μ (i + 1) = partialSum μ i + μ.getD i 0 := by
  unfold partialSum
  rw [List.sum_take_succ _ _ hi, List.getD_eq_getElem _ _ hi]

theorem ss_flatten_aux_ev : ∀ (μ : List ℕ) (c : ℕ),
    ((List.range μ.length).map fun i =>
      (List.range (μ.getD i 0)).map fun t => c + partialSum μ i + t + 1).flatten =
      List.range' (c + 1) μ.sum
  | [], c => by simp
  | m :: r, c => by
    have ih := ss_flatten_aux_ev r (c + m)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map,
      List.sum_cons, ← List.range'_append_1]
    congr 1
    · simp only [List.getD_cons_zero, partialSum, List.take_zero, List.sum_nil, add_zero]
      rw [List.range'_eq_map_range]
      apply List.map_congr_left; intro t _; omega
    · rw [← show c + m + 1 = c + 1 + m by omega, ← ih]
      congr 1
      apply List.map_congr_left; intro i _
      simp only [Function.comp_def, List.getD_cons_succ, partialSum, List.take_succ_cons,
        List.sum_cons]
      apply List.map_congr_left; intro t _; omega

theorem getD_map_range_ev (m : ℕ) (f : ℕ → ℕ) (t : ℕ) (ht : t < m) :
    ((List.range m).map f).getD t 0 = f t := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp

theorem ss_std_ev (μ : SP) : IsStdShifted_ev μ.parts (superstandard μ.parts) := by
  refine ⟨shape_superstandard_eb _, ?_, ?_, ?_⟩
  · have := ss_flatten_aux_ev μ.parts 0
    simp only [zero_add] at this
    unfold superstandard; rw [this]
  · intro i t ht
    by_cases hi : i < μ.parts.length
    · rw [ss_getD_ev _ i hi] at ht ⊢
      simp only [List.length_map, List.length_range] at ht
      rw [getD_map_range_ev _ _ t (by omega), getD_map_range_ev _ _ (t + 1) (by omega)]
      omega
    · rw [ss_getD_none_ev _ i (by omega)] at ht; simp at ht
  · intro i t ht
    have hi : i + 1 < μ.parts.length := by
      by_contra hc; rw [ss_getD_none_ev _ _ (by omega)] at ht; simp at ht
    rw [ss_getD_ev _ _ hi] at ht ⊢
    rw [ss_getD_ev _ i (by omega)]
    simp only [List.length_map, List.length_range] at ht
    have hlt := SP.part_lt μ (i := i) (j := i + 1) (by omega) hi
    unfold SP.part at hlt
    rw [partialSum_succ_ev _ i (by omega)]
    rw [getD_map_range_ev _ _ t (by omega), getD_map_range_ev _ _ (t + 1) (by omega)]
    omega


variable {la μ : SP}

theorem arr_shape_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) :
    shapeOf (arrayRows F) = μ.parts := by
  simp [shapeOf, arrayRows, List.map_ofFn, Function.comp_def]

theorem rowlen_ev (S : OTab) (hshape : shapeOf S = μ.parts) (i : ℕ) :
    (S.getD i []).length = μ.part i := by
  rw [SP.part, ← hshape]
  rcases Nat.lt_or_ge i S.length with h | h
  · simp [shapeOf, List.getD_eq_getElem?_getD, h]
  · simp [shapeOf, List.getD_eq_getElem?_getD, h]

/-- The tableau of an array: entries and the flag. -/
theorem arr_val_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (i c : ℕ) (hi : i < μ.parts.length) (hc : c < μ.part i) :
    i + 1 ≤ ((arrayRows F).getD i []).getD c 0 ∧ ((arrayRows F).getD i []).getD c 0 ≤ la.len ∧
      c < la.part (((arrayRows F).getD i []).getD c 0 - 1) := by
  have hc' : c < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact hc
  rw [arrayRows_getD F i c hi hc']
  have := hF.fits ⟨⟨i, hi⟩, ⟨c, hc'⟩⟩
  simp only at this
  refine ⟨by omega, by omega, ?_⟩
  rw [show i + 1 + (F ⟨⟨i, hi⟩, ⟨c, hc'⟩⟩).val - 1 = i + (F ⟨⟨i, hi⟩, ⟨c, hc'⟩⟩).val by omega]
  exact this.2

theorem arr_unprimedTab_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) : IsUnprimedTab la.len μ.parts (arrayRows F) := by
  have hl := rowlen_ev (arrayRows F) (arr_shape_ev F)
  refine ⟨arr_shape_ev F, ?_, ?_, ?_⟩
  · intro row hrow x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < μ.parts.length := by simpa [arrayRows] using hi
    have hc' : c < μ.part i := by
      rw [← hl i, List.getD_eq_getElem _ _ hi]; exact hc
    have := arr_val_ev F hF i c hi' hc'
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hc] at this
    omega
  · intro i t ht
    rw [hl] at ht
    have hi := lt_len_of_lt_part μ ht
    have h1 : t + 1 < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact ht
    rw [arrayRows_getD F i t hi (by omega), arrayRows_getD F i (t + 1) hi h1]
    have := hF.row_mono ⟨i, hi⟩ t h1
    rw [Fin.le_iff_val_le_val] at this
    omega
  · intro i t ht ht'
    rw [hl] at ht ht'
    have hi := lt_len_of_lt_part μ ht
    have hi1 := lt_len_of_lt_part μ ht'
    have h1 : t + 1 < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact ht
    have h2 : t < μ.parts.get ⟨i + 1, hi1⟩ := by rw [← part_eq_get' μ (i + 1) hi1]; exact ht'
    rw [arrayRows_getD F i (t + 1) hi h1, arrayRows_getD F (i + 1) t hi1 h2]
    have := hF.col_mono ⟨i, hi⟩ ⟨i + 1, hi1⟩ (t + 1) t h1 h2 rfl (by simp; omega)
    rw [Fin.le_iff_val_le_val] at this
    omega

theorem partialSum_add_le_ev (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    partialSum l i + l.getD i 0 ≤ l.sum := by
  rw [← partialSum_succ_ev l i hi]
  unfold partialSum
  have := List.sum_take_add_sum_drop l (i + 1)
  omega

theorem blk_letter_ev (n : ℕ) (S : OTab) (hshape : shapeOf S = μ.parts) (i t : ℕ)
    (hi : i < μ.parts.length) (ht1 : 1 ≤ t) (ht : t ≤ μ.part i) :
    blk μ.parts (revComp n (readingWord S)) i t = n + 1 - (S.getD i []).getD (μ.part i - t) 0 := by
  unfold blk
  rw [show partialSum μ.parts i + t - 1 = partialSum μ.parts i + (t - 1) by omega,
    letter n μ S hshape i (t - 1) hi (by omega),
    show μ.part i - 1 - (t - 1) = μ.part i - t by omega]

/-- `T = Φ(S)` ⇒ `u = w̄(S)` has entries in `[n]`, `Q_mix(u) = U_μ`, and satisfies (i)–(iii). -/
theorem fwd_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) :
    (∀ x ∈ revComp la.len (readingWord (arrayRows F)), 1 ≤ x ∧ x ≤ la.len) ∧
      Qmix (revComp la.len (readingWord (arrayRows F))) = superstandard μ.parts ∧
      ComplementConds la μ (revComp la.len (readingWord (arrayRows F))) := by
  have hS := arr_unprimedTab_ev F hF
  obtain ⟨hshape, hent, hrow, hcol⟩ := hS
  have hl := rowlen_ev (arrayRows F) hshape
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [revComp, readingWord, List.mem_reverse, List.mem_map, List.mem_flatten] at hx
    obtain ⟨y, ⟨row, hrow', hy⟩, rfl⟩ := hx
    have := hent row hrow' y hy
    omega
  · have hC := lem_inC1 la.len μ (arrayRows F) ⟨hshape, hent, hrow, hcol⟩
    have hlen : (revComp la.len (readingWord (arrayRows F))).length = μ.size := by
      rw [← standardize_length_eb]; exact hC.1
    have hperm := standardize_perm_eb (revComp la.len (readingWord (arrayRows F)))
    have hQ := lem_Q μ _ (by rw [← hlen]; exact hperm) hC
    unfold Qmix at hQ ⊢
    rwa [standardize_of_perm_eb _ (by rw [standardize_length_eb]; exact hperm)] at hQ
  · intro i hi t ht1 ht
    rw [blk_letter_ev _ _ hshape i t hi ht1 (by omega),
      blk_letter_ev _ _ hshape i (t + 1) hi (by omega) (by omega)]
    have := hrow i (μ.part i - (t + 1)) (by rw [hl]; omega)
    rw [show μ.part i - (t + 1) + 1 = μ.part i - t by omega] at this
    omega
  · intro i hi t ht1 ht
    have hi' : i + 1 < μ.parts.length := hi
    have hlt := SP.part_lt μ (i := i) (j := i + 1) (by omega) hi
    rw [blk_letter_ev _ _ hshape (i + 1) t hi' ht1 ht,
      blk_letter_ev _ _ hshape i (t + μ.part i - μ.part (i + 1) - 1) (by omega) (by omega)
        (by omega)]
    rw [show μ.part i - (t + μ.part i - μ.part (i + 1) - 1) = μ.part (i + 1) - t + 1 by omega]
    have c1 := hcol i (μ.part (i + 1) - t) (by rw [hl]; omega) (by rw [hl]; omega)
    have e := (arr_val_ev F hF (i + 1) (μ.part (i + 1) - t) hi' (by omega)).2.1
    omega
  · intro i hi t ht1 ht
    have hi' : i < μ.parts.length := hi
    rw [blk_letter_ev _ _ hshape i t hi' ht1 ht]
    have := arr_val_ev F hF i (μ.part i - t) hi' (by omega)
    rw [show la.len - (la.len + 1 - ((arrayRows F).getD i []).getD (μ.part i - t) 0) =
      ((arrayRows F).getD i []).getD (μ.part i - t) 0 - 1 by omega]
    exact this.2.2

theorem ents_len_ev (P : STab) : (ents_eb P).length = (shapeOf P).sum := by
  simp [ents_eb, shapeOf, List.length_flatten, Function.comp_def]

/-- Every position of a word of length `|μ|` lies in a block. -/
theorem decomp_ev : ∀ (l : List ℕ) (k : ℕ), k < l.sum →
    ∃ i r, i < l.length ∧ r < l.getD i 0 ∧ k = partialSum l i + r
  | [], k, h => by simp at h
  | m :: l, k, h => by
    by_cases hk : k < m
    · exact ⟨0, k, by simp, by simpa using hk, by simp [partialSum]⟩
    · obtain ⟨i, r, hi, hr, he⟩ := decomp_ev l (k - m) (by simp at h; omega)
      refine ⟨i + 1, r, by simpa using hi, by simpa using hr, ?_⟩
      simp only [partialSum, List.take_succ_cons, List.sum_cons] at he ⊢
      omega

/-- The entry `n + 1 - b^{(i)}_{μ_i - c}` of the filling read off a word. -/
def sval_ev (la μ : SP) (u : List ℕ) (i c : ℕ) : ℕ := la.len + 1 - blk μ.parts u i (μ.part i - c)

/-- A word of length `|μ|` over `[n]` satisfying (i)–(iii) is `w̄(S)` for some `S ∈ 𝒮`. -/
theorem bwd_ev (u : List ℕ) (hr : ∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) (hlen : u.length = μ.parts.sum)
    (hc : ComplementConds la μ u) :
    ∃ F ∈ EB la μ, revComp la.len (readingWord (arrayRows F)) = u := by
  obtain ⟨c1, c2, c3⟩ := hc
  have hb : ∀ i t, i < μ.parts.length → 1 ≤ t → t ≤ μ.part i →
      1 ≤ blk μ.parts u i t ∧ blk μ.parts u i t ≤ la.len := by
    intro i t hi ht1 ht
    have := partialSum_add_le_ev μ.parts i hi
    unfold SP.part at ht
    exact hr _ (getD_mem u 0 _ (by omega))
  have hrow : ∀ i c, i < μ.parts.length → c + 1 < μ.part i →
      sval_ev la μ u i c ≤ sval_ev la μ u i (c + 1) := by
    intro i c hi hcc
    have := c1 i hi (μ.part i - c - 1) (by omega) (by omega)
    rw [show μ.part i - c - 1 + 1 = μ.part i - c by omega] at this
    unfold sval_ev
    rw [show μ.part i - (c + 1) = μ.part i - c - 1 by omega]
    omega
  have hcol : ∀ i c, i + 1 < μ.parts.length → c < μ.part (i + 1) →
      sval_ev la μ u i (c + 1) < sval_ev la μ u (i + 1) c := by
    intro i c hi hcc
    have hlt := SP.part_lt μ (i := i) (j := i + 1) (by omega) hi
    have := c2 i hi (μ.part (i + 1) - c) (by omega) (by omega)
    rw [show μ.part (i + 1) - c + μ.part i - μ.part (i + 1) - 1 = μ.part i - (c + 1) by omega]
      at this
    have b1 := hb i (μ.part i - (c + 1)) (by omega) (by omega) (by omega)
    unfold sval_ev
    omega
  have hrange : ∀ i c, i < μ.parts.length → c < μ.part i →
      1 ≤ sval_ev la μ u i c ∧ sval_ev la μ u i c ≤ la.len ∧
        c < la.part (sval_ev la μ u i c - 1) := by
    intro i c hi hcc
    have b1 := hb i (μ.part i - c) hi (by omega) (by omega)
    have := c3 i hi (μ.part i - c) (by omega) (by omega)
    unfold sval_ev
    refine ⟨by omega, by omega, ?_⟩
    rw [show la.len + 1 - blk μ.parts u i (μ.part i - c) - 1 =
      la.len - blk μ.parts u i (μ.part i - c) by omega]
    omega
  have hrow0 : ∀ i, i < μ.parts.length → ∀ c, c < μ.part i →
      sval_ev la μ u i 0 ≤ sval_ev la μ u i c := by
    intro i hi c
    induction c with
    | zero => intro _; exact le_refl _
    | succ c ih => intro hcc; exact le_trans (ih (by omega)) (hrow i c hi hcc)
  have hge : ∀ i, i < μ.parts.length → ∀ c, c < μ.part i → i + 1 ≤ sval_ev la μ u i c := by
    intro i
    induction i with
    | zero => intro hi c hcc; exact (hrange 0 c hi hcc).1
    | succ i ih =>
      intro hi c hcc
      have hlt := SP.part_lt μ (i := i) (j := i + 1) (by omega) hi
      have h1 := ih (by omega) 0 (by omega)
      have h2 := hrow0 i (by omega) 1 (by omega)
      have h3 := hcol i 0 hi (by omega)
      have h4 := hrow0 (i + 1) hi c hcc
      simp only [zero_add] at h3
      omega
  have hcell : ∀ v : Cell μ.parts.length (fun i => μ.parts.get i), v.2.val < μ.part v.1.val :=
    fun v => by rw [part_eq_get μ v.1]; exact v.2.isLt
  let F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len := fun v =>
    ⟨sval_ev la μ u v.1.val v.2.val - (v.1.val + 1), by
      have := hrange v.1.val v.2.val v.1.isLt (hcell v); omega⟩
  have hFv : ∀ v, (F v).val = sval_ev la μ u v.1.val v.2.val - (v.1.val + 1) := fun v => rfl
  have hB : IsBArray la μ F := by
    constructor
    · intro i t h
      rw [Fin.le_iff_val_le_val, hFv, hFv]
      have := hrow i.val t i.isLt (by rw [part_eq_get μ i]; exact h)
      simp only; omega
    · intro i i' t t' ht ht' h1 h2
      rw [Fin.le_iff_val_le_val, hFv, hFv]
      simp only
      have e : t = t' + 1 := by omega
      subst e
      have := hcol i.val t' (by rw [h1]; exact i'.isLt) (by
        rw [h1, part_eq_get μ i']; exact ht')
      have g := hge i.val i.isLt (t' + 1) (by rw [part_eq_get μ i]; exact ht)
      rw [← h1]; omega
    · intro v
      have h1 := hrange v.1.val v.2.val v.1.isLt (hcell v)
      have h2 := hge v.1.val v.1.isLt v.2.val (hcell v)
      rw [hFv]
      rw [show v.1.val + (sval_ev la μ u v.1.val v.2.val - (v.1.val + 1)) =
        sval_ev la μ u v.1.val v.2.val - 1 by omega]
      exact ⟨by omega, h1.2.2⟩
  refine ⟨F, by simpa [EB] using hB, ?_⟩
  have hshape := arr_shape_ev F
  have hwlen : (revComp la.len (readingWord (arrayRows F))).length = μ.parts.sum := by
    rw [revComp_eq, List.length_flatten, ← hshape]
    simp [shapeOf, Function.comp_def]
  apply List.ext_getElem (by rw [hwlen, hlen])
  intro k h1 h2
  obtain ⟨i, r, hi, hr', rfl⟩ := decomp_ev μ.parts k (by rw [← hwlen]; exact h1)
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  have hrp : r < μ.part i := hr'
  rw [letter la.len μ (arrayRows F) hshape i r hi hrp]
  have hc' : μ.part i - 1 - r < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; omega
  rw [arrayRows_getD F i _ hi hc', hFv]
  simp only
  have g := hge i hi (μ.part i - 1 - r) (by omega)
  have b1 := hb i (r + 1) hi (by omega) (by omega)
  have : sval_ev la μ u i (μ.part i - 1 - r) = la.len + 1 - blk μ.parts u i (r + 1) := by
    unfold sval_ev; rw [show μ.part i - (μ.part i - 1 - r) = r + 1 by omega]
  have e : blk μ.parts u i (r + 1) = u.getD (partialSum μ.parts i + r) 0 := by
    unfold blk; rw [show partialSum μ.parts i + (r + 1) - 1 = partialSum μ.parts i + r by omega]
  rw [← e]; omega

end MixEv

/-- **Remark (rem:gap)** — cited (Haiman, Serrano): semistandard shifted mixed insertion is a
  bijection onto pairs `(P, Q)`, so `u(T)` exists for every `T ∈ MST_P(μ, n)`. -/
theorem umix_exists (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    ∃ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ n) ∧ Pmix u = T ∧ Qmix u = superstandard μ.parts :=
  haiman_serrano_mixed_surjective_cited n μ T hT _ (MixEv.ss_std_ev μ)

/-- **Proposition (prop:complement).** -/
theorem prop_complement (la μ : SP) (h : μ.Subset la) (T : STab) (hT : InSOOT la μ.parts T) :
    (∀ u u' : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) → (∀ x ∈ u', 1 ≤ x ∧ x ≤ la.len) →
      Pmix u = T → Qmix u = superstandard μ.parts →
      Pmix u' = T → Qmix u' = superstandard μ.parts → u = u') ∧
    ((∃ F ∈ EB la μ, Phi F = T) ↔
      ∃ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) ∧ Pmix u = T ∧
        Qmix u = superstandard μ.parts ∧ ComplementConds la μ u) := by
  refine ⟨fun u u' _ _ hP hQ hP' hQ' =>
    MixEv.mix_unique_ev u u' (hP.trans hP'.symm) (hQ.trans hQ'.symm), ?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    have hB : IsBArray la μ F := by simpa [EB] using hF
    obtain ⟨h1, h2, h3⟩ := MixEv.fwd_ev F hB
    exact ⟨_, h1, rfl, h2, h3⟩
  · rintro ⟨u, hr, hP, hQ, hc⟩
    have hlen : u.length = μ.parts.sum := by
      rw [← (ents_Pmix_eb u).length_eq, MixEv.ents_len_ev, shape_Pmix_eb, hQ,
        shape_superstandard_eb]
    obtain ⟨F, hF, hu⟩ := MixEv.bwd_ev u hr hlen hc
    exact ⟨F, hF, by unfold Phi PhiRows; rw [hu]; exact hP⟩

/-! ## Type A mechanism -/

/-- An ordinary tableau of strict shape is valid in shifted position:
  `Y(a+1, t) > Y(a, t+1)` whenever row `a+1` has a `t`-th entry (0-based here). -/
def ValidShifted (Y : OTab) : Prop :=
  ∀ a t, t < (Y.getD (a + 1) []).length →
    (Y.getD a []).getD (t + 1) 0 < (Y.getD (a + 1) []).getD t 0

/-! ### CITED BLOCK (Schensted insertion and evacuation; phi-evac session) — literature facts
  used by `prop_typeA`. Each is `sorry` until formalized. -/

/-- A semistandard Young tableau (left-justified rows) with entries in `[n]`.
  (`IsSSYT_fu` in Further.lean is the same definition.) -/
def IsSSYT_ev (n : ℕ) (Y : OTab) : Prop :=
  (∀ row ∈ Y, row ≠ []) ∧ (∀ i, (Y.getD (i + 1) []).length ≤ (Y.getD i []).length) ∧
  (∀ row ∈ Y, ∀ x ∈ row, 1 ≤ x ∧ x ≤ n) ∧
  (∀ i t, t + 1 < (Y.getD i []).length → (Y.getD i []).getD t 0 ≤ (Y.getD i []).getD (t + 1) 0) ∧
  (∀ i t, t < (Y.getD (i + 1) []).length → (Y.getD i []).getD t 0 < (Y.getD (i + 1) []).getD t 0)

/-- **Cited** — M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*,
  Math. Scand. 12 (1963); see B. Sagan, *The Symmetric Group*, 2nd ed., Ch. 3 (Thm 3.2.3,
  Thm 3.9.4), as used in Remark (rem:gap) and Prop. (prop:typeA) of the note. For a semistandard
  `Y` with entries in `[n]`: `P_RSK(w(Y)) = Y`, `evac(P_RSK(w)) = P_RSK(w̄)`, and evacuation is
  a shape-preserving involution. With `evacA n Y = P_RSK(w̄(Y))` this reads as follows.
  (`schutzenberger_evacA_invol_cited` in Further.lean is an alias.) -/
theorem schutzenberger_evacA_involution_cited (n : ℕ) (Y : OTab) (hY : IsSSYT_ev n Y) :
    evacA n (evacA n Y) = Y ∧ shapeOf (evacA n Y) = shapeOf Y := by
  sorry

/-- **Cited** — C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13
  (1961), Part II; see Sagan, *The Symmetric Group*, §3.4 ff. (insertion of words via
  standardization). Schensted insertion commutes with standardization: `P_RSK(u)` is
  `P_RSK(st u)` with each label replaced by its letter (used in the proof of Prop. (prop:typeA):
  "Schensted insertion commutes with standardization"). Checked by `#eval` on all words of length
  `≤ 7` over `[2]`, `≤ 6` over `[3]`, `≤ 5` over `[4]`, `≤ 4` over `[5]`. -/
theorem schensted_Prsk_standardize_cited (u : List ℕ) :
    Prsk u = (Prsk (standardize u)).map fun row => row.map fun e =>
      u.getD ((standardize u).idxOf e) 0 := by
  sorry

/-- **Cited** — C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13
  (1961); see Sagan, *The Symmetric Group*, Thm 3.1.1 and §3.4 ff.: the insertion tableau of a
  word over `[n]` is semistandard with entries in `[n]`. (`schensted_Prsk_ssyt_cited` in
  Further.lean is an alias.) -/
theorem schensted_Prsk_semistandard_cited (n : ℕ) (u : List ℕ) (hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ n) :
    IsSSYT_ev n (Prsk u) := by
  sorry

/-- **Cited** — C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13
  (1961); M.-P. Schützenberger (1963); see Sagan, *The Symmetric Group*, 2nd ed., Thm. 3.6.6:
  the symmetry of the Robinson–Schensted correspondence, `Q_RSK(w) = P_RSK(w⁻¹)` for a
  permutation `w` (used in Step 1 of Lemma (lem:Q) of the note). Checked by `#eval` on all
  permutations of length `≤ 7`. -/
theorem schensted_symmetry_cited (w : List ℕ) (hw : w.Perm (List.range' 1 w.length)) :
    Qrsk w = Prsk (invPerm_eb w) := by
  sorry

/-! ### End of CITED BLOCK (Schensted insertion and evacuation) -/

namespace TypeAEv

open MixEv


/-- Number of primed entries. -/
def pc_ev (P : STab) : ℕ := ((P.map fun r => r.map (·.2)).flatten).count true

/-- `1` for a primed letter. -/
def b_ev (v : ML) : ℕ := if v.2 then 1 else 0

theorem pc_zero_ev (P : STab) : pc_ev P = 0 ↔ Unprimed P := by
  simp only [pc_ev, List.count_eq_zero, List.mem_flatten, List.mem_map, Unprimed]
  constructor
  · intro h row hrow e he
    by_contra hc
    exact h ⟨row.map (·.2), ⟨row, hrow, rfl⟩, List.mem_map.mpr ⟨e, he, by simpa using hc⟩⟩
  · rintro h ⟨l, ⟨row, hrow, rfl⟩, hl⟩
    obtain ⟨e, he, het⟩ := List.mem_map.mp hl
    rw [h row hrow e he] at het; exact Bool.noConfusion het

theorem pc_set_ev (P : STab) (i : ℕ) (r : List ML) (hi : i < P.length) :
    pc_ev (P.set i r) + ((P.getD i []).map (·.2)).count true = pc_ev P + (r.map (·.2)).count true := by
  have e1 : P = P.take i ++ (P.getD i []) :: P.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi]; simp
  have e2 : P.set i r = P.take i ++ r :: P.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  rw [e2]
  conv_rhs => rw [e1]
  simp only [pc_ev, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.count_append]
  omega

theorem rc_set_ev (row : List ML) (pos : ℕ) (v : ML) (hp : pos < row.length) :
    ((row.set pos v).map (·.2)).count true + b_ev (row.getD pos (0, false)) =
      (row.map (·.2)).count true + b_ev v := by
  have e1 : row = row.take pos ++ (row.getD pos (0, false)) :: row.drop (pos + 1) := by
    rw [List.getD_eq_getElem _ _ hp]; simp
  have e2 : row.set pos v = row.take pos ++ v :: row.drop (pos + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hp)]
  rw [e2]
  conv_rhs => rw [e1]
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, b_ev]
  cases v.2 <;> cases (row.getD pos (0, false)).2 <;> simp <;> omega

theorem pc_setset_ev (P : STab) (i pos : ℕ) (v : ML) (hi : i < P.length)
    (hp : pos < (P.getD i []).length) :
    pc_ev (P.set i ((P.getD i []).set pos v)) + b_ev ((P.getD i []).getD pos (0, false)) =
      pc_ev P + b_ev v := by
  have h1 := pc_set_ev P i ((P.getD i []).set pos v) hi
  have h2 := rc_set_ev (P.getD i []) pos v hp
  omega

theorem b_le_one_ev (v : ML) : b_ev v ≤ 1 := by unfold b_ev; split_ifs <;> omega

theorem pc_appendAt_ev (P : STab) (r : ℕ) (v : ML) : pc_ev (appendAt P r v) = pc_ev P + b_ev v := by
  have e : ∀ row : List ML, ((row ++ [v]).map (·.2)).count true =
      (row.map (·.2)).count true + b_ev v := by
    intro row
    simp only [List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, b_ev]
    cases v.2 <;> simp
  unfold appendAt
  split_ifs with h
  · have := pc_set_ev P r (P.getD r [] ++ [v]) h
    rw [e] at this
    omega
  · have := e []
    simp only [List.nil_append, List.map_nil, List.count_nil, zero_add] at this
    simp only [pc_ev, List.map_append, List.flatten_append, List.count_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [List.map_cons, List.map_nil] at this
    rw [this]

/-- Primes are never lost in a step. -/
theorem pc_step_ev (P : STab) (val : ML) (m : Mode) (i : ℕ) :
    (∀ P' r, step_eb P val m i = .done P' r → pc_ev P' = pc_ev P + b_ev val) ∧
    (∀ P' v m' i', step_eb P val m i = .cont P' v m' i' →
      pc_ev P + b_ev val ≤ pc_ev P' + b_ev v) := by
  cases m with
  | row =>
    cases hf : (P.getD i []).findIdx? (fun y => decide (val.1 < y.1)) with
    | none =>
      rw [row_step_none_eb P val i hf]
      refine ⟨fun P' r h => ?_, fun P' v m' i' h => by simp at h⟩
      simp only [StepR_eb.done.injEq] at h
      rw [← h.1, pc_appendAt_ev]
    | some pos =>
      have hpos := (findIdx_some_eb hf).1
      have hi : i < P.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hpos
        simp at hpos
      rw [row_step_some_eb P val i pos hi hf]
      have key := pc_setset_ev P i pos val hi hpos
      refine ⟨fun P' r h => ?_, fun P' v m' i' h => ?_⟩
      · unfold rowBump_eb at h; split_ifs at h
      · unfold rowBump_eb at h
        split_ifs at h with h1 h2
        · simp only [StepR_eb.cont.injEq] at h
          rw [← h.1, ← h.2.1]
          have hb : b_ev (((P.getD i []).getD pos (0, false)).1, true) = 1 := rfl
          have := b_le_one_ev ((P.getD i []).getD pos (0, false))
          rw [hb]; omega
        · simp only [StepR_eb.cont.injEq] at h
          rw [← h.1, ← h.2.1]; omega
        · simp only [StepR_eb.cont.injEq] at h
          rw [← h.1, ← h.2.1]; omega
  | col =>
    cases hf : (List.filter (fun r => decide (val.1 < (getE P r i).1)) (colRows P i)).head? with
    | none =>
      rw [col_step_none_eb P val i hf]
      refine ⟨fun P' r h => ?_, fun P' v m' i' h => by simp at h⟩
      simp only [StepR_eb.done.injEq] at h
      rw [← h.1, pc_appendAt_ev]
    | some r =>
      rw [col_step_some_eb P val i r hf]
      have hr := mem_colRows_eb (head_filter_some_eb hf).1
      have key := pc_setset_ev P r (i - r) val hr.1 (by omega)
      refine ⟨fun P' r' h => ?_, fun P' v m' i' h => ?_⟩
      · unfold colBump_eb at h; split_ifs at h
      · unfold colBump_eb at h
        have hz : getE P r i = (P.getD r []).getD (i - r) (0, false) := rfl
        split_ifs at h <;>
        · simp only [StepR_eb.cont.injEq] at h
          rw [← h.1, ← h.2.1, hz]; omega

theorem pc_run_ev (B : ℕ) : ∀ (f : ℕ) (P : STab) (val : ML) (m : Mode) (i : ℕ),
    (∀ e ∈ ents_eb P, e ≤ B) → val.1 ≤ B → B - val.1 < f →
    pc_ev P + b_ev val ≤ pc_ev (mixedInsertAux f P val m i).1 := by
  intro f
  induction f with
  | zero => intro P val m i _ _ h; omega
  | succ f ih =>
    intro P val m i hB hv hf
    rw [mixedInsertAux_succ_eb]
    obtain ⟨hd, hc⟩ := step_content_eb P val m i
    obtain ⟨pd, pcn⟩ := pc_step_ev P val m i
    cases hs : step_eb P val m i with
    | done P' r => simp only [runR_eb]; rw [pd P' r hs]
    | cont P' v m' i' =>
      obtain ⟨hp, hlt, hmem⟩ := hc P' v m' i' hs
      have hvB := hB _ hmem
      have := ih P' v m' i' (bound_next_eb hp hB hv) hvB (by omega)
      have := pcn P' v m' i' hs
      simp only [runR_eb]; omega

theorem rsk_none_ev (row : List ℕ) (rest : OTab) (x : ℕ)
    (h : row.findIdx? (fun y => decide (x < y)) = none) :
    rskInsert (row :: rest) x = ((row ++ [x]) :: rest, 0) := by
  simp [rskInsert, h]

theorem rsk_some_ev (row : List ℕ) (rest : OTab) (x p : ℕ)
    (h : row.findIdx? (fun y => decide (x < y)) = some p) :
    rskInsert (row :: rest) x =
      ((row.set p x) :: (rskInsert rest (row.getD p 0)).1, (rskInsert rest (row.getD p 0)).2 + 1) := by
  simp [rskInsert, h]

theorem absRows_getD_row_ev (P : STab) (i : ℕ) :
    (absRows P).getD i [] = (P.getD i []).map (·.1) := by
  simp only [absRows, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp

theorem findIdx_abs_ev (row : List ML) (v : ℕ) :
    (row.map (·.1)).findIdx? (fun y => decide (v < y)) =
      row.findIdx? (fun y => decide (v < y.1)) := by
  rw [List.findIdx?_map]; rfl

theorem unprimed_set_ev (P : STab) (i pos : ℕ) (v : ℕ) (hP : Unprimed P) :
    Unprimed (P.set i ((P.getD i []).set pos (v, false))) := by
  intro row hrow e he
  rcases List.mem_or_eq_of_mem_set hrow with h | h
  · exact hP row h e he
  · subst h
    rcases List.mem_or_eq_of_mem_set he with h' | h'
    · by_cases hi : i < P.length
      · exact hP _ (getD_mem P [] i hi) e h'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h'; simp at h'
    · rw [h']

theorem absRows_drop_ev (P : STab) (i : ℕ) (hil : i < P.length) :
    (absRows P).drop i = (P.getD i []).map (·.1) :: (absRows P).drop (i + 1) := by
  have hl : i < (absRows P).length := by simpa [absRows] using hil
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  rw [← absRows_getD_row_ev, List.getD_eq_getElem _ _ hl]

theorem absRows_set_ev (P : STab) (i : ℕ) (r : List ML) (hil : i < P.length) :
    absRows (P.set i r) = (absRows P).take i ++ r.map (·.1) :: (absRows P).drop (i + 1) := by
  have hl : i < (absRows P).length := by simpa [absRows] using hil
  have : absRows (P.set i r) = (absRows P).set i (r.map (·.1)) := by simp [absRows, List.map_set]
  rw [this, List.set_eq_take_append_cons_drop]
  simp only [hl, ↓reduceIte]

theorem take_mid_ev {α : Type*} (A : List α) (i : ℕ) (r : α) (D : List α) (hi : i ≤ A.length) :
    (A.take i ++ r :: D).take (i + 1) = A.take i ++ [r] ∧
      (A.take i ++ r :: D).drop (i + 1) = D := by
  have hl : (A.take i).length = i := by simp; omega
  constructor
  · rw [List.take_append, hl]; simp
  · rw [List.drop_append, hl]; simp [List.drop_of_length_le (by omega : (A.take i).length ≤ i + 1)]

/-- **Remark (rem:gap)(ii)** for one insertion: an insertion of an unprimed letter that produces no
  primed entry is the Schensted row insertion of the rows from row `i` on. -/
theorem row_sim_ev (B : ℕ) : ∀ (f : ℕ) (P : STab) (v i : ℕ), Unprimed P → i ≤ P.length →
    (∀ e ∈ ents_eb P, e ≤ B) → v ≤ B → B - v < f →
    Unprimed (mixedInsertAux f P (v, false) .row i).1 →
    absRows (mixedInsertAux f P (v, false) .row i).1 =
      (absRows P).take i ++ (rskInsert ((absRows P).drop i) v).1 := by
  intro f
  induction f with
  | zero => intro P v i _ _ _ _ h; omega
  | succ f ih =>
    intro P v i hP hi hB hv hf hU
    rw [mixedInsertAux_succ_eb] at hU ⊢
    have hlenA : (absRows P).length = P.length := by simp [absRows]
    cases hfi : (P.getD i []).findIdx? (fun y => decide (((v, false) : ML).1 < y.1)) with
    | none =>
      rw [row_step_none_eb P (v, false) i hfi]
      simp only [runR_eb]
      by_cases hil : i < P.length
      · rw [absRows_drop_ev P i hil, rsk_none_ev _ _ _ (by rw [findIdx_abs_ev]; exact hfi)]
        unfold appendAt
        simp only [hil, ↓reduceIte]
        rw [absRows_set_ev _ _ _ hil]
        simp
      · have hie : i = P.length := by omega
        subst hie
        unfold appendAt
        simp only [hil, ↓reduceIte]
        rw [List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
        simp [absRows, rskInsert]
    | some pos =>
      have hpos := (findIdx_some_eb hfi).1
      have hil : i < P.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hpos
        simp at hpos
      have hy : ((P.getD i []).getD pos (0, false)).2 = false :=
        hP _ (getD_mem P [] i hil) _ (getD_mem _ (0, false) pos hpos)
      obtain ⟨-, hc⟩ := step_content_eb P (v, false) .row i
      rw [row_step_some_eb P (v, false) i pos hil hfi] at hU hc ⊢
      unfold rowBump_eb at hU hc ⊢
      by_cases h0 : pos = 0
      · exfalso
        subst h0
        simp only [hy, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte] at hU hc
        obtain ⟨hp, hlt, hmem⟩ := hc _ _ _ _ rfl
        simp only [runR_eb] at hU
        have hyB := hB _ hmem
        simp only at hlt hyB
        have := pc_run_ev B f _ (((P.getD i []).getD 0 (0, false)).1, true) .col (i + 1)
          (bound_next_eb hp hB (show ((v, false) : ML).1 ≤ B from hv)) hyB (by simp only; omega)
        rw [(pc_zero_ev _).mpr hU] at this
        have hb : b_ev (((P.getD i []).getD 0 (0, false)).1, true) = 1 := rfl
        omega
      · simp only [hy, Bool.not_false, Bool.true_and, beq_iff_eq, h0, ↓reduceIte] at hU hc ⊢
        obtain ⟨hp, hlt, hmem⟩ := hc _ _ _ _ rfl
        simp only [runR_eb] at hU ⊢
        have hyB := hB _ hmem
        have hye : (P.getD i []).getD pos (0, false) =
            (((P.getD i []).getD pos (0, false)).1, false) := Prod.ext rfl hy
        rw [hye] at hU ⊢
        have := ih (P.set i ((P.getD i []).set pos (v, false)))
          ((P.getD i []).getD pos (0, false)).1 (i + 1) (unprimed_set_ev P i pos v hP)
          (by simp; omega) (bound_next_eb hp hB (show ((v, false) : ML).1 ≤ B from hv)) hyB
          (by omega) hU
        rw [this, absRows_drop_ev P i hil,
          rsk_some_ev _ _ _ pos (by rw [findIdx_abs_ev]; exact hfi)]
        have hg : ((P.getD i []).map (·.1)).getD pos 0 = ((P.getD i []).getD pos (0, false)).1 := by
          rw [List.getD_eq_getElem _ _ (by simpa using hpos), List.getD_eq_getElem _ _ hpos]
          simp
        rw [hg, absRows_set_ev _ _ _ hil]
        obtain ⟨t1, t2⟩ := take_mid_ev (absRows P) i (((P.getD i []).set pos (v, false)).map (·.1))
          ((absRows P).drop (i + 1)) (by omega)
        rw [t1, t2]
        simp [List.map_set]

theorem rsk_foldl_fst_ev : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab),
    (l.foldl (fun (PQ : OTab × OTab) (xt : ℕ × ℕ) =>
      let r := rskInsert PQ.1 xt.1
      (r.1, appendAt PQ.2 r.2 (xt.2 + 1))) PQ).1 =
      (l.map Prod.fst).foldl (fun R x => (rskInsert R x).1) PQ.1 := by
  intro l
  induction l with
  | nil => intro PQ; rfl
  | cons a l ih => intro PQ; simp only [List.foldl_cons, List.map_cons]; rw [ih]

theorem Prsk_fold_ev (w : List ℕ) : Prsk w = w.foldl (fun R x => (rskInsert R x).1) [] := by
  unfold Prsk rskPQ
  rw [rsk_foldl_fst_ev, List.zipIdx_map_fst]

/-- Whole words: if the result is unprimed, every intermediate tableau is, and the rows are those
  of Schensted insertion. -/
theorem fold_sim_ev (B f : ℕ) (hf : B < f) : ∀ (l : List ℕ) (P : STab),
    (∀ e ∈ ents_eb P, e ≤ B) → (∀ x ∈ l, x ≤ B) → Unprimed (l.foldl (insF_eb f) P) →
    Unprimed P ∧
      absRows (l.foldl (insF_eb f) P) = l.foldl (fun R x => (rskInsert R x).1) (absRows P) := by
  intro l
  induction l with
  | nil => intro P _ _ h; exact ⟨h, rfl⟩
  | cons x l ih =>
    intro P hP hl hU
    simp only [List.foldl_cons] at hU ⊢
    have hx := hl x (by simp)
    have h1 := run_content_eb B f P (x, false) .row 0 hP hx (by simp only; omega)
    have hP' : ∀ e ∈ ents_eb (insF_eb f P x), e ≤ B := by
      intro e he
      have := h1.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hP e h
      · rw [h]; exact hx
    obtain ⟨hU1, hEq⟩ := ih (insF_eb f P x) hP' (fun y hy => hl y (by simp [hy])) hU
    have hpc := pc_run_ev B f P (x, false) .row 0 hP hx (by simp only; omega)
    have hUP : Unprimed P := (pc_zero_ev P).mp (by
      have h0 := (pc_zero_ev _).mpr hU1
      have hb : b_ev (x, false) = 0 := rfl
      unfold insF_eb at h0
      omega)
    have hs := row_sim_ev B f P x 0 hUP (by omega) hP hx (by omega) hU1
    refine ⟨hUP, ?_⟩
    rw [hEq]
    congr 1


/-- **Remark (rem:gap)(i),(ii)**: if `P_mix(u)` is unprimed, no diagonal entry was bumped, every
  step was a Schensted row insertion, and the rows are those of `P_RSK(u)`. -/
theorem rows_step_ev (u : List ℕ) (h : Unprimed (Pmix u)) : absRows (Pmix u) = Prsk u := by
  have hUm : Unprimed (mixedPQ (standardize u)).1 := by
    intro row hrow e he
    exact h (row.map fun e => (u.getD ((standardize u).idxOf e.1) 0, e.2))
      (by unfold Pmix; exact List.mem_map.mpr ⟨row, hrow, rfl⟩)
      (u.getD ((standardize u).idxOf e.1) 0, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hA : absRows (mixedPQ (standardize u)).1 = Prsk (standardize u) := by
    rw [Prsk_fold_ev]
    have := fold_sim_ev ((standardize u).length + 1) (4 * (standardize u).length + 4)
      (by omega) (standardize u) [] (by simp [ents_eb])
      (fun x hx => by
        have := standardize_le_eb u x hx; rw [standardize_length_eb]; omega)
      (by rw [← mixedPQ_fst_eb]; exact hUm)
    rw [mixedPQ_fst_eb]
    exact this.2
  rw [schensted_Prsk_standardize_cited u, ← hA]
  simp [Pmix, absRows, Function.comp_def]

theorem absRows_getD_ev (T : STab) (i t : ℕ) :
    ((absRows T).getD i []).getD t 0 = ((T.getD i []).getD t (0, false)).1 := by
  simp only [absRows, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i]? with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases row[t]? <;> simp

theorem part_anti_ev (μ : SP) (i : ℕ) : μ.part (i + 1) ≤ μ.part i := by
  by_cases h : i + 1 < μ.parts.length
  · exact (SP.part_lt μ (i := i) (j := i + 1) (by omega) h).le
  · simp [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : μ.parts.length ≤ i + 1)]

theorem valid_of_unprimedTab_ev (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    ValidShifted X := by
  obtain ⟨hshape, -, -, hcol⟩ := hX
  have hl := rowlen_ev X hshape
  intro a t ht
  rw [hl] at ht
  have h1 := lt_len_of_lt_part μ ht
  have := SP.part_lt μ (i := a) (j := a + 1) (by omega) h1
  exact hcol a t (by rw [hl]; omega) (by rw [hl]; exact ht)

theorem ssyt_of_unprimedTab_ev (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    IsSSYT_ev n X := by
  obtain ⟨hshape, hent, hrow, hcol⟩ := hX
  have hl := rowlen_ev X hshape
  refine ⟨?_, ?_, hent, hrow, ?_⟩
  · intro row hrow' hne
    have : row.length ∈ shapeOf X := List.mem_map.2 ⟨row, hrow', rfl⟩
    rw [hshape] at this
    have := μ.pos _ this
    rw [hne] at this; simp at this
  · intro i; rw [hl, hl]; exact part_anti_ev μ i
  · intro i t ht
    rw [hl] at ht
    have h1 := lt_len_of_lt_part μ ht
    have := SP.part_lt μ (i := i) (j := i + 1) (by omega) h1
    have r := hrow i t (by rw [hl]; omega)
    have c := hcol i t (by rw [hl]; omega) (by rw [hl]; exact ht)
    omega

theorem eq_unprimed_ev (T : STab) (hU : Unprimed T) : T = unprimedSTab (absRows T) := by
  have e : unprimedSTab (absRows T) = T.map (fun row => row.map fun e => (e.1, false)) := by
    simp [unprimedSTab, absRows, Function.comp_def]
  rw [e]
  conv_lhs => rw [← List.map_id T]
  apply List.map_congr_left; intro row hrow
  conv_lhs => rw [id, ← List.map_id row]
  apply List.map_congr_left; intro e he
  exact Prod.ext rfl (hU row hrow e he)

theorem toFilling_ent_ev (n : ℕ) (hn : 0 < n) (μ : SP) (T : STab) (hs : shapeOf T = μ.parts)
    (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (v : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (T.getD v.1.val []).getD v.2.val (0, false) =
        ((toFilling n hn μ.parts T).absv v, (toFilling n hn μ.parts T).pr v) ∧
      v.1.val < T.length ∧ v.2.val < (T.getD v.1.val []).length := by
  have hl : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
  have hil := v.1.isLt
  have hi : v.1.val < T.length := by omega
  have r1 : (T.getD v.1.val []).length = μ.parts.get v.1 := by
    have := congrArg (fun l => l[v.1.val]?) hs
    simp only [shapeOf, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hil] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ hi]; simpa using this
  have hlt : v.2.val < (T.getD v.1.val []).length := by rw [r1]; exact v.2.isLt
  refine ⟨?_, hi, hlt⟩
  have hmem := hr _ (getD_mem T [] _ hi) _ (getD_mem _ (0, false) _ hlt)
  unfold Filling.absv Filling.pr toFilling
  simp only
  rw [List.getD_eq_getElem _ _ hlt] at hmem ⊢
  rw [List.getD_eq_getElem _ _ hlt]
  apply Prod.ext
  · simp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rfl

theorem revComp_mem_ev (n : ℕ) (X : OTab) (hent : ∀ row ∈ X, ∀ x ∈ row, 1 ≤ x ∧ x ≤ n) :
    ∀ x ∈ revComp n (readingWord X), 1 ≤ x ∧ x ≤ n := by
  intro x hx
  simp only [revComp, readingWord, List.mem_reverse, List.mem_map, List.mem_flatten] at hx
  obtain ⟨y, ⟨row, hrow', hy⟩, rfl⟩ := hx
  have := hent row hrow' y hy
  omega

/-- If `Φ(X)` is unprimed, its rows form an unprimed shifted tableau of shape `μ`
  (uses Haiman Prop. 3.2 and `lem_Q` for the shape). -/
theorem unprimedTab_Phi_ev (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (hU : Unprimed (PhiRows n X)) : IsUnprimedTab n μ.parts (absRows (PhiRows n X)) := by
  have hsh : shapeOf (PhiRows n X) = μ.parts := shape_of_C1_eb μ _ (lem_inC1 n μ X hX)
  have hsh' : shapeOf (absRows (PhiRows n X)) = μ.parts := by
    rw [← hsh]; simp [absRows, shapeOf, Function.comp_def]
  have hu := revComp_mem_ev n X hX.2.1
  have hr : ∀ row ∈ PhiRows n X, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n := by
    intro row hrow e he
    apply hu
    apply (ents_Pmix_eb _).mem_iff.mp
    simp only [ents_eb, List.mem_flatten, List.mem_map]
    exact ⟨row.map (·.1), ⟨row, hrow, rfl⟩, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  have hent : ∀ row ∈ absRows (PhiRows n X), ∀ x ∈ row, 1 ≤ x ∧ x ≤ n := by
    intro row hrow x hx
    simp only [absRows, List.mem_map] at hrow
    obtain ⟨row', hrow', rfl⟩ := hrow
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hr row' hrow' e he
  by_cases hμ : 0 < μ.parts.length
  · have hn : 0 < n := by
      have hl := rowlen_ev X hX.1 0
      have hp := part_pos μ hμ
      have := hX.2.1 _ (getD_mem X [] 0 (by
        have : X.length = μ.parts.length := by rw [← hX.1]; simp [shapeOf]
        omega)) _ (getD_mem _ 0 0 (by omega))
      omega
    have hM := haiman_Pmix_semistandard_cited n hn _ hu μ.parts hsh
    have hM' : IsMSTP (toFilling n hn μ.parts (PhiRows n X)) := by
      have := hM
      simp only [SP.MSTPL, MSTP, mem_filter, mem_univ, true_and] at this
      exact this
    have hl := rowlen_ev _ hsh'
    have hval : ∀ (v : Cell μ.parts.length (fun i => μ.parts.get i)),
        ((absRows (PhiRows n X)).getD v.1.val []).getD v.2.val 0 =
          (toFilling n hn μ.parts (PhiRows n X)).absv v ∧
        (toFilling n hn μ.parts (PhiRows n X)).pr v = false := by
      intro v
      obtain ⟨e, hi', hlt'⟩ := toFilling_ent_ev n hn μ (PhiRows n X) hsh hr v
      have hm := hU _ (getD_mem (PhiRows n X) [] v.1.val hi') _
        (getD_mem _ (0, false) v.2.val hlt')
      rw [absRows_getD_ev, e]
      rw [e] at hm
      exact ⟨rfl, hm⟩
    refine ⟨hsh', hent, ?_, ?_⟩
    · intro i t ht
      rw [hl] at ht
      have hi := lt_len_of_lt_part μ ht
      have h1 : t + 1 < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact ht
      have h0 : t < μ.parts.get ⟨i, hi⟩ := by omega
      have := absv_le_of_cd_le _ _ _ (hM'.row_mono ⟨i, hi⟩ t h1)
      have v1 := (hval ⟨⟨i, hi⟩, ⟨t, h0⟩⟩).1
      have v2 := (hval ⟨⟨i, hi⟩, ⟨t + 1, h1⟩⟩).1
      simp only at v1 v2
      rw [v1, v2]; exact this
    · intro i t ht ht'
      rw [hl] at ht ht'
      have hi := lt_len_of_lt_part μ ht
      have hi1 := lt_len_of_lt_part μ ht'
      have h1 : t + 1 < μ.parts.get ⟨i, hi⟩ := by rw [← part_eq_get' μ i hi]; exact ht
      have h2 : t < μ.parts.get ⟨i + 1, hi1⟩ := by rw [← part_eq_get' μ (i + 1) hi1]; exact ht'
      have c := absv_le_of_cd_le _ _ _
        (hM'.col_mono ⟨i, hi⟩ ⟨i + 1, hi1⟩ (t + 1) t h1 h2 rfl (by simp; omega))
      have ne := hM'.unprimed_col ⟨i, hi⟩ ⟨i + 1, hi1⟩ (t + 1) t h1 h2 (by simp [Fin.lt_def])
        (by simp; omega) (hval ⟨⟨i, hi⟩, ⟨t + 1, h1⟩⟩).2 (hval ⟨⟨i + 1, hi1⟩, ⟨t, h2⟩⟩).2
      have v1 := (hval ⟨⟨i, hi⟩, ⟨t + 1, h1⟩⟩).1
      have v2 := (hval ⟨⟨i + 1, hi1⟩, ⟨t, h2⟩⟩).1
      simp only at v1 v2
      rw [v1, v2]; omega
  · have hl := rowlen_ev _ hsh'
    have h0 : ∀ i, μ.part i = 0 := fun i => by
      simp [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : μ.parts.length ≤ i)]
    exact ⟨hsh', hent, fun i t ht => by rw [hl, h0] at ht; omega,
      fun i t ht => by rw [hl, h0] at ht; omega⟩


/-! #### Violations persist under Schensted insertion -/

/-- A violation of validity in shifted position: `R(a+1, t) ≤ R(a, t+1)` (0-based). -/
def Viol_ev (R : OTab) : Prop :=
  ∃ a t, t < (R.getD (a + 1) []).length ∧ t + 1 < (R.getD a []).length ∧
    (R.getD (a + 1) []).getD t 0 ≤ (R.getD a []).getD (t + 1) 0

def RowsW_ev (R : OTab) : Prop :=
  ∀ a t, t + 1 < (R.getD a []).length → (R.getD a []).getD t 0 ≤ (R.getD a []).getD (t + 1) 0

def ColsS_ev (R : OTab) : Prop :=
  ∀ a t, t < (R.getD (a + 1) []).length → t < (R.getD a []).length →
    (R.getD a []).getD t 0 < (R.getD (a + 1) []).getD t 0

def StrictShape_ev (R : OTab) : Prop :=
  ∀ a, (R.getD (a + 1) []).length ≠ 0 → (R.getD (a + 1) []).length < (R.getD a []).length

theorem not_valid_of_viol_ev (R : OTab) (h : Viol_ev R) : ¬ ValidShifted R := by
  obtain ⟨a, t, h1, -, h3⟩ := h
  intro hV
  have := hV a t h1
  omega

theorem rowsW_tail_ev {row : List ℕ} {rest : OTab} (h : RowsW_ev (row :: rest)) : RowsW_ev rest :=
  fun a t ht => by simpa using h (a + 1) t (by simpa using ht)

theorem colsS_tail_ev {row : List ℕ} {rest : OTab} (h : ColsS_ev (row :: rest)) : ColsS_ev rest :=
  fun a t h1 h2 => by simpa using h (a + 1) t (by simpa using h1) (by simpa using h2)

theorem strict_tail_ev {row : List ℕ} {rest : OTab} (h : StrictShape_ev (row :: rest)) :
    StrictShape_ev rest :=
  fun a h1 => by simpa using h (a + 1) (by simpa using h1)

theorem row_le_ev (row : List ℕ)
    (hw : ∀ t, t + 1 < row.length → row.getD t 0 ≤ row.getD (t + 1) 0) :
    ∀ d j, j + d < row.length → row.getD j 0 ≤ row.getD (j + d) 0 := by
  intro d
  induction d with
  | zero => intro j _; exact le_refl _
  | succ d ih => intro j hj; exact le_trans (ih j (by omega)) (hw (j + d) hj)

theorem fi_some_ev {row : List ℕ} {x q : ℕ}
    (h : row.findIdx? (fun y => decide (x < y)) = some q) :
    q < row.length ∧ x < row.getD q 0 ∧ ∀ j < q, row.getD j 0 ≤ x := by
  obtain ⟨hl, hp, hj⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨hl, by rw [List.getD_eq_getElem _ _ hl]; simpa using hp, fun j hjq => ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using hj j hjq

theorem fi_none_ev {row : List ℕ} {x : ℕ}
    (h : row.findIdx? (fun y => decide (x < y)) = none) :
    ∀ j < row.length, row.getD j 0 ≤ x := by
  intro j hj
  have := List.findIdx?_eq_none_iff.mp h (row.getD j 0) (getD_mem row 0 j hj)
  simpa using this

/-- Inserting into `rest` does not shorten its first row and does not increase its entries. -/
theorem first_row_ev (rest : OTab) (y : ℕ) :
    (rest.getD 0 []).length ≤ ((rskInsert rest y).1.getD 0 []).length ∧
      ∀ t < (rest.getD 0 []).length,
        ((rskInsert rest y).1.getD 0 []).getD t 0 ≤ (rest.getD 0 []).getD t 0 := by
  cases rest with
  | nil => simp
  | cons r1 r2 =>
    cases hf : r1.findIdx? (fun z => decide (y < z)) with
    | none =>
      rw [rsk_none_ev _ _ _ hf]
      simp only [List.getD_cons_zero, List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, fun t ht => ?_⟩
      rw [getD_concat_eb]; simp only [show t ≠ r1.length by omega, ↓reduceIte]; exact le_refl _
    | some q =>
      rw [rsk_some_ev _ _ _ q hf]
      obtain ⟨f1, f2, -⟩ := fi_some_ev hf
      simp only [List.getD_cons_zero, List.length_set]
      refine ⟨le_refl _, fun t ht => ?_⟩
      rw [getD_set_eb]
      split_ifs with hq
      · rw [← hq.1]; omega
      · exact le_refl _

/-- **Prop. (prop:typeA), "Violations persist".** -/
theorem viol_persist_ev : ∀ (R : OTab) (x : ℕ), RowsW_ev R → ColsS_ev R → StrictShape_ev R →
    StrictShape_ev (rskInsert R x).1 → Viol_ev R → Viol_ev (rskInsert R x).1
  | [], x, _, _, _, _, hv => by
    obtain ⟨a, t, h1, -, -⟩ := hv
    simp at h1
  | row :: rest, x, hw, hcs, hs, hs', hv => by
    obtain ⟨a, t, h1, h2, h3⟩ := hv
    cases hf : row.findIdx? (fun y => decide (x < y)) with
    | none =>
      rw [rsk_none_ev _ _ _ hf]
      cases a with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add] at h1 h2 h3
        refine ⟨0, t, by simpa using h1, by simp; omega, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
        rw [getD_concat_eb]
        simp only [show t + 1 ≠ row.length by omega, ↓reduceIte]
        exact h3
      | succ a => exact ⟨a + 1, t, by simpa using h1, by simpa using h2, by simpa using h3⟩
    | some p =>
      rw [rsk_some_ev _ _ _ p hf] at hs' ⊢
      simp only at hs' ⊢
      cases a with
      | succ a =>
        have hv' : Viol_ev rest := ⟨a, t, by simpa using h1, by simpa using h2, by simpa using h3⟩
        obtain ⟨a', t', g1, g2, g3⟩ := viol_persist_ev rest (row.getD p 0) (rowsW_tail_ev hw)
          (colsS_tail_ev hcs) (strict_tail_ev hs) (strict_tail_ev hs') hv'
        exact ⟨a' + 1, t', by simpa using g1, by simpa using g2, by simpa using g3⟩
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add] at h1 h2 h3
        by_cases hp : p = t + 1
        · subst hp
          cases rest with
          | nil => simp at h1
          | cons row1 rest2 =>
            simp only [List.getD_cons_zero] at h1 h3
            have hw1 : ∀ s, s + 1 < row1.length → row1.getD s 0 ≤ row1.getD (s + 1) 0 :=
              fun s hs1 => by simpa using hw 1 s (by simpa using hs1)
            have hw0 : ∀ s, s + 1 < row.length → row.getD s 0 ≤ row.getD (s + 1) 0 :=
              fun s hs1 => by simpa using hw 0 s (by simpa using hs1)
            have hle : ∀ j, j ≤ t → row1.getD j 0 ≤ row.getD (t + 1) 0 := by
              intro j hj
              have := row_le_ev row1 hw1 (t - j) j (by omega)
              rw [show j + (t - j) = t by omega] at this
              omega
            have hcol : t + 1 < row1.length → row.getD (t + 1) 0 < row1.getD (t + 1) 0 :=
              fun hlt => by simpa using hcs 0 (t + 1) (by simpa using hlt) (by simpa using h2)
            cases hf1 : row1.findIdx? (fun z => decide (row.getD (t + 1) 0 < z)) with
            | none =>
              have hall := fi_none_ev hf1
              have hlen : row1.length = t + 1 := by
                by_contra hne
                have hlt : t + 1 < row1.length := by omega
                have := hall (t + 1) hlt
                have := hcol hlt
                omega
              rw [rsk_none_ev _ _ _ hf1] at hs' ⊢
              have hs0 := hs' 0 (by simp)
              simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add, List.length_append,
                List.length_cons, List.length_nil, List.length_set] at hs0
              refine ⟨0, t + 1, by simp; omega, by simp; omega, ?_⟩
              simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
              rw [getD_concat_eb, getD_set_eb]
              simp only [hlen, ↓reduceIte, show ¬ (t + 1 = t + 1 + 1 ∧ t + 1 < row.length) by omega]
              exact hw0 (t + 1) (by omega)
            | some q =>
              obtain ⟨fq1, fq2, fq3⟩ := fi_some_ev hf1
              have hq : q = t + 1 := by
                have h1' : t < q := by
                  by_contra hc
                  have := hle q (by omega)
                  omega
                by_contra hne
                have := fq3 (t + 1) (by omega)
                have := hcol (by omega)
                omega
              subst hq
              rw [rsk_some_ev _ _ _ (t + 1) hf1] at hs' ⊢
              have hs0 : row1.length < row.length := by
                have := hs 0 (by
                  simp only [zero_add, List.getD_cons_succ, List.getD_cons_zero]; omega)
                simpa using this
              refine ⟨0, t + 1, by simp; omega, by simp; omega, ?_⟩
              simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
              rw [getD_set_eb, getD_set_eb]
              simp only [fq1, and_self, ↓reduceIte,
                show ¬ (t + 1 = t + 1 + 1 ∧ t + 1 < row.length) by omega]
              exact hw0 (t + 1) (by omega)
        · obtain ⟨l1, l2⟩ := first_row_ev rest (row.getD p 0)
          refine ⟨0, t, lt_of_lt_of_le h1 l1, by simpa using h2, ?_⟩
          simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
          rw [getD_set_eb]
          simp only [show ¬ (p = t + 1 ∧ p < row.length) by omega, ↓reduceIte]
          exact le_trans (l2 t h1) h3

/-! #### A violation appears at the first diagonal bump -/

/-- Below row `i`, column `0` strictly increases. -/
def Col0_ev (P : STab) (i : ℕ) : Prop :=
  ∀ r, i ≤ r → 0 < ln_eb P (r + 1) → ev_eb P r 0 < ev_eb P (r + 1) 0

/-- From row `i` on, rows weakly increase. -/
def RowW_ev (P : STab) (i : ℕ) : Prop :=
  ∀ r, i ≤ r → ∀ t, t + 1 < ln_eb P r → ev_eb P r t ≤ ev_eb P r (t + 1)

theorem col0_of_valid_ev {P : STab} (hV : Valid_eb P) : Col0_ev P 0 := by
  intro r _ h
  have hl := lt_len_of_ln_eb h
  have h1 := hV.shape r hl
  have h2 := hV.row r 0 (by omega)
  have h3 := hV.col r 0 h
  omega

theorem rowW_of_valid_ev {P : STab} (hV : Valid_eb P) : RowW_ev P 0 :=
  fun r _ t ht => (hV.row r t ht).le

theorem absRows_len_ev (P : STab) (r : ℕ) : ((absRows P).getD r []).length = ln_eb P r := by
  rw [absRows_getD_row_ev, List.length_map]; rfl

theorem absRows_ev_ev (P : STab) (r t : ℕ) : ((absRows P).getD r []).getD t 0 = ev_eb P r t :=
  absRows_getD_ev P r t

/-- If the first entry of the first row of `rest` (if any) exceeds `y`, inserting `y` puts it at the
  start of the first row. -/
theorem first_bump_ev (rest : OTab) (y : ℕ)
    (h : 0 < (rest.getD 0 []).length → y < (rest.getD 0 []).getD 0 0) :
    0 < ((rskInsert rest y).1.getD 0 []).length ∧
      ((rskInsert rest y).1.getD 0 []).getD 0 0 = y := by
  cases rest with
  | nil => simp [rskInsert]
  | cons r1 r2 =>
    simp only [List.getD_cons_zero] at h
    cases hf : r1.findIdx? (fun z => decide (y < z)) with
    | none =>
      rw [rsk_none_ev _ _ _ hf]
      have hall := fi_none_ev hf
      have h0 : r1.length = 0 := by
        by_contra hne
        have := hall 0 (by omega)
        have := h (by omega)
        omega
      simp only [List.getD_cons_zero, List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, ?_⟩
      rw [getD_concat_eb]; simp [h0]
    | some q =>
      obtain ⟨f1, f2, f3⟩ := fi_some_ev hf
      have hq : q = 0 := by
        by_contra hne
        have := f3 0 (by omega)
        have := h (by omega)
        omega
      subst hq
      rw [rsk_some_ev _ _ _ 0 hf]
      simp only [List.getD_cons_zero, List.length_set]
      refine ⟨f1, ?_⟩
      rw [getD_set_eb]; simp [f1]

theorem drop_getD_ev (L : List (List ℕ)) (i : ℕ) : (L.drop (i + 1)).getD 0 [] = L.getD (i + 1) [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem unprimed_appendAt_ev (P : STab) (i v : ℕ) (hP : Unprimed P) :
    Unprimed (appendAt P i (v, false)) := by
  rw [← pc_zero_ev] at hP ⊢
  rw [pc_appendAt_ev, hP]; rfl

/-- **Prop. (prop:typeA), "A violation appears".** If inserting an unprimed letter into an
  unprimed tableau produces a primed entry (a diagonal entry is bumped), the Schensted insertion
  of the same letter creates a violation, provided the new shape is strict. -/
theorem appear_ev (B : ℕ) : ∀ (f : ℕ) (P : STab) (v i : ℕ), Unprimed P → i ≤ P.length →
    Col0_ev P i → RowW_ev P i →
    (∀ e ∈ ents_eb P, e ≤ B) → v ≤ B → B - v < f →
    ¬ Unprimed (mixedInsertAux f P (v, false) .row i).1 →
    StrictShape_ev (rskInsert ((absRows P).drop i) v).1 →
    Viol_ev (rskInsert ((absRows P).drop i) v).1 := by
  intro f
  induction f with
  | zero => intro P v i _ _ _ _ _ _ h; omega
  | succ f ih =>
    intro P v i hP hi hc0 hrw hB hv hf hU hs'
    rw [mixedInsertAux_succ_eb] at hU
    cases hfi : (P.getD i []).findIdx? (fun y => decide (((v, false) : ML).1 < y.1)) with
    | none =>
      rw [row_step_none_eb P (v, false) i hfi] at hU
      exact absurd (unprimed_appendAt_ev P i v hP) hU
    | some pos =>
      have hpos := (findIdx_some_eb hfi).1
      have hil : i < P.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hpos
        simp at hpos
      have hy : ((P.getD i []).getD pos (0, false)).2 = false :=
        hP _ (getD_mem P [] i hil) _ (getD_mem _ (0, false) pos hpos)
      obtain ⟨-, hc⟩ := step_content_eb P (v, false) .row i
      rw [row_step_some_eb P (v, false) i pos hil hfi] at hU hc
      unfold rowBump_eb at hU hc
      have hg : ((P.getD i []).map (·.1)).getD pos 0 = ((P.getD i []).getD pos (0, false)).1 := by
        rw [List.getD_eq_getElem _ _ (by simpa using hpos), List.getD_eq_getElem _ _ hpos]
        simp
      rw [absRows_drop_ev P i hil,
        rsk_some_ev _ _ _ pos (by rw [findIdx_abs_ev]; exact hfi), hg] at hs' ⊢
      simp only at hs' ⊢
      by_cases h0 : pos = 0
      · subst h0
        have hlen : ((P.getD i []).map (·.1)).length = ln_eb P i := by simp [ln_eb]
        have hb := first_bump_ev ((absRows P).drop (i + 1)) ((P.getD i []).getD 0 (0, false)).1 (by
          intro hpos1
          rw [drop_getD_ev] at hpos1 ⊢
          rw [absRows_len_ev] at hpos1
          rw [absRows_ev_ev]
          exact hc0 i (le_refl _) hpos1)
        obtain ⟨hb1, hb2⟩ := hb
        have hs0 := hs' 0 (by
          simp only [zero_add, List.getD_cons_succ, List.getD_cons_zero]; omega)
        simp only [zero_add, List.getD_cons_succ, List.getD_cons_zero, List.length_set, hlen] at hs0
        have h2 : 1 < ln_eb P i := by omega
        refine ⟨0, 0, ?_, ?_, ?_⟩
        · simp only [zero_add, List.getD_cons_succ, List.getD_cons_zero]; exact hb1
        · simp only [zero_add, List.getD_cons_zero, List.length_set, hlen]; exact h2
        · simp only [zero_add, List.getD_cons_succ, List.getD_cons_zero]
          rw [hb2, getD_set_eb]
          simp only [show ¬ (0 = 1 ∧ 0 < ((P.getD i []).map (·.1)).length) by omega, ↓reduceIte]
          have := hrw i (le_refl _) 0 (by omega)
          have e1 : ((P.getD i []).map (·.1)).getD 1 0 = ev_eb P i 1 := by
            rw [← absRows_getD_row_ev]; exact absRows_ev_ev P i 1
          rw [e1]; exact this
      · simp only [hy, Bool.not_false, Bool.true_and, beq_iff_eq, h0, ↓reduceIte] at hU hc
        obtain ⟨hp, hlt, hmem⟩ := hc _ _ _ _ rfl
        simp only [runR_eb] at hU
        have hyB := hB _ hmem
        have hye : (P.getD i []).getD pos (0, false) =
            (((P.getD i []).getD pos (0, false)).1, false) := Prod.ext rfl hy
        rw [hye] at hU
        have hdrop : (absRows (P.set i ((P.getD i []).set pos (v, false)))).drop (i + 1) =
            (absRows P).drop (i + 1) := by
          rw [absRows_set_ev _ _ _ hil]
          exact (take_mid_ev (absRows P) i _ _ (by simp [absRows]; omega)).2
        have hv' := ih (P.set i ((P.getD i []).set pos (v, false)))
          ((P.getD i []).getD pos (0, false)).1 (i + 1) (unprimed_set_ev P i pos v hP)
          (by simp; omega)
          (fun r hr h1 => by
            rw [ln_set_eb] at h1
            rw [ev_set_eb P i pos r 0 (v, false) hil hpos,
              ev_set_eb P i pos (r + 1) 0 (v, false) hil hpos]
            simp only [show ¬ (r = i ∧ 0 = pos) by omega, show ¬ (r + 1 = i ∧ 0 = pos) by omega,
              ↓reduceIte]
            exact hc0 r (by omega) h1)
          (fun r hr t ht => by
            rw [ln_set_eb] at ht
            rw [ev_set_eb P i pos r t (v, false) hil hpos,
              ev_set_eb P i pos r (t + 1) (v, false) hil hpos]
            simp only [show ¬ (r = i ∧ t = pos) by omega, show ¬ (r = i ∧ t + 1 = pos) by omega,
              ↓reduceIte]
            exact hrw r (by omega) t ht)
          (bound_next_eb hp hB (show ((v, false) : ML).1 ≤ B from hv)) hyB
          (by have : v < ((P.getD i []).getD pos (0, false)).1 := hlt
              omega) hU (by rw [hdrop]; exact strict_tail_ev hs')
        rw [hdrop] at hv'
        obtain ⟨a', t', g1, g2, g3⟩ := hv'
        exact ⟨a' + 1, t', by simpa using g1, by simpa using g2, by simpa using g3⟩

/-! #### Whole words -/

theorem fold_viol_ev (B f : ℕ) (hf : B < f) : ∀ (l : List ℕ) (P : STab) (R : OTab),
    Valid_eb P → (ents_eb P ++ l).Nodup → (∀ e ∈ ents_eb P, e ≤ B) → (∀ x ∈ l, x ≤ B) →
    (Unprimed P → absRows P = R) → (¬ Unprimed P → Viol_ev R) →
    (∀ j, j ≤ l.length →
      RowsW_ev ((l.take j).foldl (fun R x => (rskInsert R x).1) R) ∧
      ColsS_ev ((l.take j).foldl (fun R x => (rskInsert R x).1) R) ∧
      StrictShape_ev ((l.take j).foldl (fun R x => (rskInsert R x).1) R)) →
    ¬ Unprimed (l.foldl (insF_eb f) P) →
    Viol_ev (l.foldl (fun R x => (rskInsert R x).1) R) := by
  intro l
  induction l with
  | nil => intro P R _ _ _ _ _ h2 _ hU; exact h2 hU
  | cons x l ih =>
    intro P R hV hN hB hl h1 h2 hG hU
    simp only [List.foldl_cons] at hU ⊢
    have hx := hl x (by simp)
    have hNx : ((x, false) : ML).1 :: ents_eb P |>.Nodup := by
      have : (ents_eb P ++ x :: l).Nodup := hN
      rw [List.nodup_append] at this
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, this.1⟩
      exact this.2.2 x hmem x (by simp) rfl
    have hc := run_content_eb B f P (x, false) .row 0 hB hx (by simp only; omega)
    have hV1 := (run_valid_eb B f P (x, false) .row 0 hV hNx (Or.inl rfl) hB hx
      (by simp only; omega)).1
    have hB1 : ∀ e ∈ ents_eb (insF_eb f P x), e ≤ B := by
      intro e he
      have := hc.subset he
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | h
      · exact hB e h
      · rw [h]; exact hx
    have hN1 : (ents_eb (insF_eb f P x) ++ l).Nodup := by
      have : (ents_eb P ++ [x] ++ l).Nodup := by simpa using hN
      exact ((hc.append_right l).nodup_iff).mpr this
    have hpc := pc_run_ev B f P (x, false) .row 0 hB hx (by simp only; omega)
    have hUP : Unprimed (insF_eb f P x) → Unprimed P := fun hU1 => (pc_zero_ev P).mp (by
      have h0 := (pc_zero_ev _).mpr hU1
      have hb : b_ev (x, false) = 0 := rfl
      unfold insF_eb at h0
      omega)
    have hG0 := hG 0 (by simp)
    have hG1 := hG 1 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.take_succ_cons, List.foldl_cons] at hG0 hG1
    apply ih (insF_eb f P x) (rskInsert R x).1 hV1 hN1 hB1 (fun y hy => hl y (by simp [hy]))
    · intro hU1
      have hP := hUP hU1
      have hs := row_sim_ev B f P x 0 hP (by omega) hB hx (by omega) hU1
      rw [← h1 hP]
      exact hs
    · intro hnU1
      by_cases hP : Unprimed P
      · have hR := h1 hP
        subst hR
        exact appear_ev B f P x 0 hP (by omega) (col0_of_valid_ev hV) (rowW_of_valid_ev hV) hB hx
          (by omega) hnU1 hG1.2.2
      · exact viol_persist_ev R x hG0.1 hG0.2.1 hG0.2.2 hG1.2.2 (h2 hP)
    · intro j hj
      have := hG (j + 1) (by simp; omega)
      simpa using this
    · exact hU

theorem getD_map_ev (row : List ℕ) (φ : ℕ → ℕ) (s : ℕ) (hs : s < row.length) :
    (row.map φ).getD s 0 = φ (row.getD s 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getD_eq_getElem _ _ hs]; simp

/-- Violations survive the passage from `st(u)` to `u`. -/
theorem viol_map_ev (R : OTab) (φ : ℕ → ℕ) (hφ : ∀ a b, a ∈ R.flatten → b ∈ R.flatten → a ≤ b → φ a ≤ φ b)
    (h : Viol_ev R) : Viol_ev (R.map fun row => row.map φ) := by
  obtain ⟨a, t, h1, h2, h3⟩ := h
  have hrow : ∀ i, (R.map fun row => row.map φ).getD i [] = (R.getD i []).map φ := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases R[i]? <;> simp
  have hmem : ∀ i s, s < (R.getD i []).length → (R.getD i []).getD s 0 ∈ R.flatten := by
    intro i s hs
    have hi : i < R.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hs
      simp at hs
    exact List.mem_flatten.mpr ⟨_, getD_mem R [] i hi, getD_mem _ 0 s hs⟩
  refine ⟨a, t, by rw [hrow]; simpa using h1, by rw [hrow]; simpa using h2, ?_⟩
  rw [hrow, hrow, getD_map_ev _ _ _ h1, getD_map_ev _ _ _ h2]
  exact hφ _ _ (hmem _ _ h1) (hmem _ _ h2) h3

/-- The letter of a label is weakly increasing in the label. -/
theorem letter_mono_ev (u : List ℕ) (a b : ℕ) (ha : a ∈ standardize u) (hb : b ∈ standardize u)
    (hab : a ≤ b) :
    u.getD ((standardize u).idxOf a) 0 ≤ u.getD ((standardize u).idxOf b) 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hnd := standardize_nodup_eb u
  rw [List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]
  rw [standardize_length_eb] at hi hj
  by_contra hc
  push Not at hc
  have := st_lt u j i hj hi (Or.inl hc)
  rw [List.getD_eq_getElem _ _ (by rw [standardize_length_eb]; exact hj),
    List.getD_eq_getElem _ _ (by rw [standardize_length_eb]; exact hi)] at this
  omega

/-! #### The recording tableau records the shapes of the prefixes -/

/-- One step of `rskPQ`. -/
def stepPQ_ev (PQ : OTab × OTab) (xt : ℕ × ℕ) : OTab × OTab :=
  ((rskInsert PQ.1 xt.1).1, appendAt PQ.2 (rskInsert PQ.1 xt.1).2 (xt.2 + 1))

theorem rskPQ_eq_ev (w : List ℕ) : rskPQ w = w.zipIdx.foldl stepPQ_ev ([], []) := rfl

theorem rsk_shape_ev : ∀ (R : OTab) (x : ℕ),
    shapeOf (rskInsert R x).1 = incAt_eb (shapeOf R) (rskInsert R x).2
  | [], x => by simp [rskInsert, shapeOf, incAt_eb]
  | row :: rest, x => by
    cases hf : row.findIdx? (fun y => decide (x < y)) with
    | none =>
      rw [rsk_none_ev _ _ _ hf]
      simp [shapeOf, incAt_eb]
    | some p =>
      rw [rsk_some_ev _ _ _ p hf]
      have ih := rsk_shape_ev rest (row.getD p 0)
      simp only [shapeOf, List.map_cons, List.length_set] at ih ⊢
      rw [ih]
      unfold incAt_eb
      simp only [List.length_cons, List.length_map, Nat.add_lt_add_iff_right, List.getD_cons_succ]
      split_ifs <;> simp

theorem fold_shape_ev : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab), shapeOf PQ.1 = shapeOf PQ.2 →
    shapeOf (l.foldl stepPQ_ev PQ).1 = shapeOf (l.foldl stepPQ_ev PQ).2 := by
  intro l
  induction l with
  | nil => intro PQ h; exact h
  | cons a l ih =>
    intro PQ h
    simp only [List.foldl_cons]
    apply ih
    simp only [stepPQ_ev]
    rw [rsk_shape_ev, shape_appendAt_gen_eb, h]

theorem fold_fst_ev : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab),
    (l.foldl stepPQ_ev PQ).1 = (l.map Prod.fst).foldl (fun R x => (rskInsert R x).1) PQ.1 := by
  intro l
  induction l with
  | nil => intro PQ; rfl
  | cons a l ih => intro PQ; simp only [List.foldl_cons, List.map_cons]; rw [ih]; rfl

/-- Rows restricted to labels `≤ j`. -/
def fk_ev (j : ℕ) (Q : OTab) : OTab := Q.map fun row => row.filter fun e => decide (e ≤ j)

theorem fk_appendAt_ev (j : ℕ) (Q : OTab) (r e : ℕ) (he : j < e) :
    ∃ m, fk_ev j (appendAt Q r e) = fk_ev j Q ++ List.replicate m [] := by
  unfold appendAt
  split_ifs with h
  · refine ⟨0, ?_⟩
    simp only [fk_ev, List.map_set, List.replicate_zero, List.append_nil]
    have : (Q.getD r [] ++ [e]).filter (fun e => decide (e ≤ j)) =
        (Q.getD r []).filter (fun e => decide (e ≤ j)) := by
      rw [List.filter_append]; simp; omega
    rw [this, List.getD_eq_getElem _ _ h]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_set, List.getElem_map]
    split_ifs with hi
    · subst hi; rfl
    · rfl
  · refine ⟨1, ?_⟩
    simp [fk_ev]; omega

theorem fk_fold_ev (j : ℕ) : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab), (∀ a ∈ l, j ≤ a.2) →
    ∃ m, fk_ev j (l.foldl stepPQ_ev PQ).2 = fk_ev j PQ.2 ++ List.replicate m [] := by
  intro l
  induction l with
  | nil => intro PQ _; exact ⟨0, by simp⟩
  | cons a l ih =>
    intro PQ hl
    simp only [List.foldl_cons]
    obtain ⟨m, hm⟩ := ih (stepPQ_ev PQ a) (fun b hb => hl b (by simp [hb]))
    obtain ⟨m0, hm0⟩ := fk_appendAt_ev j PQ.2 (rskInsert PQ.1 a.1).2 (a.2 + 1)
      (by have := hl a (by simp); omega)
    refine ⟨m0 + m, ?_⟩
    rw [hm]
    simp only [stepPQ_ev]
    rw [hm0, List.append_assoc, ← List.replicate_add]

theorem fk_id_ev (j : ℕ) (Q : OTab) (h : ∀ row ∈ Q, ∀ e ∈ row, e ≤ j) : fk_ev j Q = Q := by
  unfold fk_ev
  conv_rhs => rw [← List.map_id Q]
  apply List.map_congr_left
  intro row hrow
  simp only [id]
  rw [List.filter_eq_self]
  intro e he
  simpa using h row hrow e he

theorem mem_appendAt_ev (Q : OTab) (r e : ℕ) : ∀ row ∈ appendAt Q r e, ∀ x ∈ row,
    x = e ∨ ∃ row' ∈ Q, x ∈ row' := by
  intro row hrow x hx
  unfold appendAt at hrow
  split_ifs at hrow with h
  · rcases List.mem_or_eq_of_mem_set hrow with h1 | h1
    · exact Or.inr ⟨row, h1, hx⟩
    · subst h1
      rcases List.mem_append.mp hx with h2 | h2
      · exact Or.inr ⟨_, getD_mem Q [] r h, h2⟩
      · left; simpa using h2
  · rcases List.mem_append.mp hrow with h1 | h1
    · exact Or.inr ⟨row, h1, hx⟩
    · simp only [List.mem_singleton] at h1; subst h1; left; simpa using hx

theorem fold_le_ev (j : ℕ) : ∀ (l : List (ℕ × ℕ)) (PQ : OTab × OTab), (∀ a ∈ l, a.2 < j) →
    (∀ row ∈ PQ.2, ∀ e ∈ row, e ≤ j) → ∀ row ∈ (l.foldl stepPQ_ev PQ).2, ∀ e ∈ row, e ≤ j := by
  intro l
  induction l with
  | nil => intro PQ _ h; exact h
  | cons a l ih =>
    intro PQ hl h
    simp only [List.foldl_cons]
    apply ih _ (fun b hb => hl b (by simp [hb]))
    intro row hrow e he
    rcases mem_appendAt_ev _ _ _ row hrow e he with h1 | ⟨row', hr', hx⟩
    · have := hl a (by simp); omega
    · exact h row' hr' e hx

theorem filter_ss_len_ev (c j : ℕ) : ∀ m,
    (((List.range m).map fun t => c + t + 1).filter fun e => decide (e ≤ j)).length =
      min m (j - c) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    by_cases h : c + m + 1 ≤ j
    · simp [h]; omega
    · simp [h]; omega

theorem getD_append_rep_ev (Q : OTab) (m a : ℕ) :
    (Q ++ List.replicate m []).getD a [] = Q.getD a [] := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : a < Q.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : Q.length ≤ a)]
    cases hh : (List.replicate m ([] : List ℕ))[a - Q.length]? with
    | none => rfl
    | some x =>
      have := List.mem_of_getElem? hh
      simp only [List.mem_replicate] at this
      simp [this.2]

theorem fk_getD_ev (j : ℕ) (Q : OTab) (a : ℕ) :
    (fk_ev j Q).getD a [] = (Q.getD a []).filter (fun e => decide (e ≤ j)) := by
  simp only [fk_ev, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Q[a]? <;> simp

theorem shape_getD_ev (X : OTab) (a : ℕ) : (shapeOf X).getD a 0 = (X.getD a []).length := by
  simp only [shapeOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[a]? <;> simp

/-- If `Q_RSK(w) = U^o_μ`, every shape during the Schensted insertion of `w` is strict. -/
theorem strict_of_Qrsk_ev (μ : SP) (w : List ℕ) (hQ : Qrsk w = superstandard μ.parts) (j : ℕ) :
    StrictShape_ev (Prsk (w.take j)) := by
  have hfin : (w.zipIdx.drop j).foldl stepPQ_ev ((w.zipIdx.take j).foldl stepPQ_ev ([], [])) =
      rskPQ w := by
    rw [rskPQ_eq_ev, ← List.foldl_append, List.take_append_drop]
  have hP : ((w.zipIdx.take j).foldl stepPQ_ev ([], [])).1 = Prsk (w.take j) := by
    rw [fold_fst_ev, List.map_take, List.zipIdx_map_fst, Prsk_fold_ev]
  have hsh := fold_shape_ev (w.zipIdx.take j) ([], []) rfl
  have hlt : ∀ a ∈ w.zipIdx.take j, a.2 < j := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [List.length_take, List.length_zipIdx] at hi
    simp; omega
  have hge : ∀ a ∈ w.zipIdx.drop j, j ≤ a.2 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simp
  have hle := fold_le_ev j (w.zipIdx.take j) ([], []) hlt (by simp)
  obtain ⟨m, hm⟩ := fk_fold_ev j (w.zipIdx.drop j) ((w.zipIdx.take j).foldl stepPQ_ev ([], [])) hge
  rw [hfin, fk_id_ev j _ hle] at hm
  have hQ' : (rskPQ w).2 = superstandard μ.parts := hQ
  rw [hQ'] at hm
  have key : ∀ a, ((Prsk (w.take j)).getD a []).length =
      (((superstandard μ.parts).getD a []).filter fun e => decide (e ≤ j)).length := by
    intro a
    rw [← hP, ← shape_getD_ev, hsh, shape_getD_ev, ← getD_append_rep_ev _ m, ← hm, fk_getD_ev]
  intro a hne
  have k1 := key (a + 1)
  have k0 := key a
  rw [k1] at hne
  rw [k1, k0]
  have ha1 : a + 1 < μ.parts.length := by
    by_contra hc
    rw [MixEv.ss_getD_none_ev _ _ (by omega)] at hne
    simp at hne
  rw [MixEv.ss_getD_ev _ _ ha1, filter_ss_len_ev, MixEv.partialSum_succ_ev _ a (by omega)] at hne
  rw [MixEv.ss_getD_ev _ _ ha1, filter_ss_len_ev, MixEv.partialSum_succ_ev _ a (by omega),
    MixEv.ss_getD_ev _ _ (by omega), filter_ss_len_ev]
  have := SP.part_lt μ (i := a) (j := a + 1) (by omega) ha1
  unfold SP.part at this
  omega

/-- Proof of Prop. (prop:typeA): "every shape during the Schensted insertion of `u` is strict".
  From `Q_RSK(u) = U^o_μ`, i.e. Lemma (lem:inC1), Step 1 of Lemma (lem:Q) (`Prsk_inv_C1_eb`) and
  Schensted's symmetry (`schensted_symmetry_cited`); the recording tableau records the shapes of
  the prefixes (`strict_of_Qrsk_ev`). -/
theorem strict_shapes_step_ev (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (j : ℕ) :
    StrictShape_ev (Prsk ((standardize (revComp n (readingWord X))).take j)) := by
  have hC := lem_inC1 n μ X hX
  have hperm := standardize_perm_eb (revComp n (readingWord X))
  have hlen : (standardize (revComp n (readingWord X))).length = μ.parts.sum := hC.1
  apply strict_of_Qrsk_ev μ
  rw [schensted_symmetry_cited _ (by rw [standardize_length_eb]; exact hperm)]
  exact Prsk_inv_C1_eb μ.parts μ.strict μ.pos _ (by
    rw [standardize_length_eb] at hlen; rw [← hlen]; exact hperm) hC

/-- **Prop. (prop:typeA), "⇐"**: a violation appears at the first diagonal bump, and violations
  persist; so if `evac_A(X)` is valid in shifted position, `Φ(X)` is unprimed. -/
theorem violation_step_ev (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (h : ValidShifted (evacA n X)) : Unprimed (PhiRows n X) := by
  by_contra hnU
  have hnUm : ¬ Unprimed (mixedPQ (standardize (revComp n (readingWord X)))).1 := by
    intro hUm
    apply hnU
    intro row hrow e he
    unfold PhiRows Pmix at hrow
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hUm row' hrow' e' he'
  have hperm := standardize_perm_eb (revComp n (readingWord X))
  have hmemw : ∀ x ∈ standardize (revComp n (readingWord X)),
      1 ≤ x ∧ x ≤ (standardize (revComp n (readingWord X))).length := by
    intro x hx
    have := hperm.mem_iff.mp hx
    rw [List.mem_range'_1] at this
    rw [standardize_length_eb]; omega
  have hmemw' : ∀ x, 1 ≤ x → x ≤ (standardize (revComp n (readingWord X))).length →
      x ∈ standardize (revComp n (readingWord X)) := by
    intro x h1 h2
    apply hperm.mem_iff.mpr
    rw [List.mem_range'_1]
    rw [standardize_length_eb] at h2; omega
  have hv := fold_viol_ev ((standardize (revComp n (readingWord X))).length + 1)
    (4 * (standardize (revComp n (readingWord X))).length + 4) (by omega)
    (standardize (revComp n (readingWord X))) [] [] valid_nil_eb
    (by simpa [ents_eb] using standardize_nodup_eb (revComp n (readingWord X)))
    (by simp [ents_eb]) (fun x hx => by have := hmemw x hx; omega) (fun _ => rfl)
    (fun hc => absurd (fun row hrow => by simp at hrow) hc)
    (by
      intro j hj
      rw [← Prsk_fold_ev]
      have hs := schensted_Prsk_semistandard_cited _ ((standardize (revComp n (readingWord X))).take j)
        (fun x hx => hmemw x (List.mem_of_mem_take hx))
      exact ⟨hs.2.2.2.1, fun a t h1 _ => hs.2.2.2.2 a t h1, strict_shapes_step_ev n μ X hX j⟩)
    (by rw [← mixedPQ_fst_eb]; exact hnUm)
  rw [← Prsk_fold_ev] at hv
  have hss := schensted_Prsk_semistandard_cited _ (standardize (revComp n (readingWord X))) hmemw
  have hin : ∀ a, a ∈ (Prsk (standardize (revComp n (readingWord X)))).flatten →
      a ∈ standardize (revComp n (readingWord X)) := by
    intro a ha
    obtain ⟨row, hrow, har⟩ := List.mem_flatten.mp ha
    have := hss.2.2.1 row hrow a har
    exact hmemw' a this.1 this.2
  have hv' := viol_map_ev _ (fun e => (revComp n (readingWord X)).getD
      ((standardize (revComp n (readingWord X))).idxOf e) 0)
    (fun a b ha hb hab => letter_mono_ev _ a b (hin a ha) (hin b hb) hab) hv
  rw [← schensted_Prsk_standardize_cited] at hv'
  exact not_valid_of_viol_ev _ hv' h

end TypeAEv

/-- **Proposition (prop:typeA).** -/
theorem prop_typeA (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    (Unprimed (PhiRows n X) ↔ ValidShifted (evacA n X)) ∧
      (Unprimed (PhiRows n X) →
        absRows (PhiRows n X) = evacA n X ∧ PhiRows n (absRows (PhiRows n X)) = unprimedSTab X) := by
  have rows : ∀ Z : OTab, Unprimed (PhiRows n Z) → absRows (PhiRows n Z) = evacA n Z :=
    fun Z hZ => TypeAEv.rows_step_ev _ hZ
  refine ⟨⟨fun hU => ?_, TypeAEv.violation_step_ev n μ X hX⟩, fun hU => ⟨rows X hU, ?_⟩⟩
  · rw [← rows X hU]
    exact TypeAEv.valid_of_unprimedTab_ev n μ _ (TypeAEv.unprimedTab_Phi_ev n μ X hX hU)
  · have hX' := TypeAEv.unprimedTab_Phi_ev n μ X hX hU
    have hinv := (schutzenberger_evacA_involution_cited n X
      (TypeAEv.ssyt_of_unprimedTab_ev n μ X hX)).1
    have hev : evacA n (absRows (PhiRows n X)) = X := by rw [rows X hU, hinv]
    have hU' : Unprimed (PhiRows n (absRows (PhiRows n X))) :=
      TypeAEv.violation_step_ev n μ _ hX' (by
        rw [hev]; exact TypeAEv.valid_of_unprimedTab_ev n μ X hX)
    rw [TypeAEv.eq_unprimed_ev _ hU', rows _ hU', hev]

/-! ## Shifted evacuation -/

/-- Number of letters whose first occurrence (reading order) is off the diagonal. -/
def fOff (T : STab) : ℕ :=
  let cs := cellsOf T
  ((cs.filter fun e =>
      (cs.all fun f => f.2.1 != e.2.1 || readPos (cs.map (·.1)) e.1 ≤ readPos (cs.map (·.1)) f.1)
      && e.1.1 != e.1.2).map (·.2.1)).dedup.length

/-! ### Helpers for `lem_canon` -/

namespace CanonEv

variable {n : ℕ} {μ : SP}

/-- `v` is read strictly before `u` (rows bottom to top, each left to right). -/
def Prec_ev (v u : Cell μ.parts.length (fun i => μ.parts.get i)) : Prop :=
  u.1.val < v.1.val ∨ (v.1.val = u.1.val ∧ v.2.val < u.2.val)

/-- `u` is the first occurrence of its letter. -/
def FO_ev (T : Filling n μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : Prop :=
  ∀ v, T.absv v = T.absv u → ¬ Prec_ev v u

theorem row_abs_mono_ev (T : Filling n μ.parts.length (fun i => μ.parts.get i)) (hT : IsMSTP T)
    (i : Fin μ.parts.length) : ∀ d t (ht : t < μ.parts.get i) (ht' : t + d < μ.parts.get i),
      T.absv ⟨i, ⟨t, ht⟩⟩ ≤ T.absv ⟨i, ⟨t + d, ht'⟩⟩ := by
  intro d
  induction d with
  | zero => intro t ht ht'; exact le_refl _
  | succ d ih =>
    intro t ht ht'
    exact le_trans (ih t ht (by omega)) (absv_le_of_cd_le T _ _ (hT.row_mono i (t + d) ht'))

/-- Equal letters in a row: the later one is unprimed. -/
theorem row_eq_unprimed_ev (T : Filling n μ.parts.length (fun i => μ.parts.get i)) (hT : IsMSTP T)
    (i : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i)
    (htt : t < t') (h : T.absv ⟨i, ⟨t, ht⟩⟩ = T.absv ⟨i, ⟨t', ht'⟩⟩) :
    T.pr ⟨i, ⟨t', ht'⟩⟩ = false := by
  obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
  have h1 := row_abs_mono_ev T hT i (s - t) t ht (by omega)
  have h2 := absv_le_of_cd_le T _ _ (hT.row_mono i s ht')
  simp only [show t + (s - t) = s by omega] at h1
  exact (lem_diag_a μ T hT).1 i s ht' (by omega)

/-- Equal letters in a column: the upper one is primed. -/
theorem col_eq_primed_ev (T : Filling n μ.parts.length (fun i => μ.parts.get i)) (hT : IsMSTP T)
    (i i' : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i')
    (hii : i.val < i'.val) (hc : i.val + t = i'.val + t')
    (h : T.absv ⟨i, ⟨t, ht⟩⟩ = T.absv ⟨i', ⟨t', ht'⟩⟩) :
    T.pr ⟨i, ⟨t, ht⟩⟩ = true := by
  have hi1 : i.val + 1 < μ.parts.length := by have := i'.isLt; omega
  have hg := strict_gap μ.parts μ.strict (k := i.val + 1) (i := i'.val) (by omega) i'.isLt
  rw [getD_eq_get' _ _ i'.isLt, getD_eq_get' _ _ hi1] at hg
  have hb : t - 1 < μ.parts.get ⟨i.val + 1, hi1⟩ := by
    have : t' < μ.parts.get i' := ht'
    simp only [Fin.eta] at hg; omega
  have c1 := absv_le_of_cd_le T _ _
    (hT.col_mono i ⟨i.val + 1, hi1⟩ t (t - 1) ht hb rfl (by simp; omega))
  have c2 := col_up μ.parts μ.strict T hT i'.val t' i'.isLt ht' (i'.val - (i.val + 1))
    (i.val + 1) (t - 1) hi1 hb (by omega) (by omega)
  have ht1 : t - 1 + 1 < μ.parts.get i := by omega
  have := (lem_diag_a μ T hT).2 i ⟨i.val + 1, hi1⟩ rfl (t - 1) ht1 hb (by
    simp only [Fin.eta] at c2 h ⊢
    have e : (⟨i, ⟨t - 1 + 1, ht1⟩⟩ : Cell μ.parts.length (fun i => μ.parts.get i)) =
      ⟨i, ⟨t, ht⟩⟩ := by congr 2; omega
    rw [e]; omega)
  have e : (⟨i, ⟨t - 1 + 1, ht1⟩⟩ : Cell μ.parts.length (fun i => μ.parts.get i)) =
      ⟨i, ⟨t, ht⟩⟩ := by congr 2; omega
  rwa [e] at this

theorem code_le_of_lt_ev (a b : ℕ) (p q : Bool) (h : a < b) : code a p ≤ code b q := by
  cases p <;> cases q <;> simp [code] <;> omega

/-- Changing marks of first occurrences (keeping the diagonal unprimed) stays in `MST_P`. -/
theorem markchange_ev (T T' : Filling n μ.parts.length (fun i => μ.parts.get i)) (hT : IsMSTP T)
    (habs : ∀ u, (T' u).1 = (T u).1) (hpr : ∀ u, ¬ FO_ev T u → (T' u).2 = (T u).2)
    (hdiag : ∀ (i : Fin μ.parts.length) (h : 0 < μ.parts.get i), T'.pr ⟨i, ⟨0, h⟩⟩ = false) :
    IsMSTP T' := by
  have ha : ∀ u, T'.absv u = T.absv u := fun u => by simp [Filling.absv, habs]
  constructor
  · intro i t h
    have h0 : t < μ.parts.get i := by omega
    have hle := absv_le_of_cd_le T _ _ (hT.row_mono i t h)
    simp only [Filling.cd, ha]
    rcases Nat.lt_or_ge (T.absv ⟨i, ⟨t, h0⟩⟩) (T.absv ⟨i, ⟨t + 1, h⟩⟩) with hl | hl
    · exact code_le_of_lt_ev _ _ _ _ hl
    · have heq : T.absv ⟨i, ⟨t, h0⟩⟩ = T.absv ⟨i, ⟨t + 1, h⟩⟩ := by omega
      have hnf : ¬ FO_ev T ⟨i, ⟨t + 1, h⟩⟩ := fun hf => hf ⟨i, ⟨t, h0⟩⟩ heq (Or.inr ⟨rfl, by simp⟩)
      have hp : T'.pr ⟨i, ⟨t + 1, h⟩⟩ = false := by
        simp only [Filling.pr]; rw [hpr _ hnf]
        exact row_eq_unprimed_ev T hT i t (t + 1) h0 h (by omega) heq
      rw [hp, heq]
      cases T'.pr ⟨i, ⟨t, h0⟩⟩ <;> simp [code]
  · intro i i' t t' ht ht' h1 h2
    have hle := absv_le_of_cd_le T _ _ (hT.col_mono i i' t t' ht ht' h1 h2)
    simp only [Filling.cd, ha]
    rcases Nat.lt_or_ge (T.absv ⟨i, ⟨t, ht⟩⟩) (T.absv ⟨i', ⟨t', ht'⟩⟩) with hl | hl
    · exact code_le_of_lt_ev _ _ _ _ hl
    · have heq : T.absv ⟨i, ⟨t, ht⟩⟩ = T.absv ⟨i', ⟨t', ht'⟩⟩ := by omega
      have hnf : ¬ FO_ev T ⟨i, ⟨t, ht⟩⟩ := fun hf => hf ⟨i', ⟨t', ht'⟩⟩ heq.symm (Or.inl (by simp; omega))
      have hp : T'.pr ⟨i, ⟨t, ht⟩⟩ = true := by
        simp only [Filling.pr]; rw [hpr _ hnf]
        exact col_eq_primed_ev T hT i i' t t' ht ht' (by omega) (by omega) heq
      rw [hp, heq]
      cases T'.pr ⟨i', ⟨t', ht'⟩⟩ <;> simp [code]
  · intro i t t' ht ht' htt hp hp' habs'
    rw [ha, ha] at habs'
    have hnf : ¬ FO_ev T ⟨i, ⟨t', ht'⟩⟩ := fun hf => hf ⟨i, ⟨t, ht⟩⟩ habs' (Or.inr ⟨rfl, by simp; omega⟩)
    have : T.pr ⟨i, ⟨t', ht'⟩⟩ = true := by
      simp only [Filling.pr] at hp' ⊢; rw [← hpr _ hnf]; exact hp'
    rw [row_eq_unprimed_ev T hT i t t' ht ht' htt habs'] at this
    exact Bool.noConfusion this
  · intro i i' t t' ht ht' hii h2 hp hp' habs'
    rw [ha, ha] at habs'
    have hnf : ¬ FO_ev T ⟨i, ⟨t, ht⟩⟩ := fun hf => hf ⟨i', ⟨t', ht'⟩⟩ habs'.symm
      (Or.inl (show i.val < i'.val from hii))
    have : T.pr ⟨i, ⟨t, ht⟩⟩ = false := by
      simp only [Filling.pr] at hp ⊢; rw [← hpr _ hnf]; exact hp
    rw [col_eq_primed_ev T hT i i' t t' ht ht' hii h2 habs'] at this
    exact Bool.noConfusion this
  · exact hdiag

/-! ### Canonical forms and counting -/

abbrev FlEv (n : ℕ) (μ : SP) := Filling n μ.parts.length (fun i => μ.parts.get i)
abbrev ClEv (μ : SP) := Cell μ.parts.length (fun i => μ.parts.get i)

open Classical in
/-- Unprime all first occurrences. -/
noncomputable def can_ev (T : FlEv n μ) : FlEv n μ := fun u => if FO_ev T u then ((T u).1, false) else T u

/-- Canonical: first occurrences unprimed. -/
def CanF_ev (T : FlEv n μ) : Prop := ∀ u, FO_ev T u → T.pr u = false

open Classical in
/-- Off-diagonal first occurrences. -/
noncomputable def offFO_ev (T : FlEv n μ) : Finset (ClEv μ) := univ.filter fun u => FO_ev T u ∧ u.2.val ≠ 0

open Classical in
/-- Set the marks of the off-diagonal first occurrences of `c`: primed exactly on `A`. -/
noncomputable def setMarks_ev (c : FlEv n μ) (A : Finset (ClEv μ)) : FlEv n μ :=
  fun u => if u ∈ offFO_ev c then ((c u).1, decide (u ∈ A)) else c u

theorem FO_congr_ev (T T' : FlEv n μ) (h : ∀ u, (T' u).1 = (T u).1) (u : ClEv μ) :
    FO_ev T' u ↔ FO_ev T u := by
  have ha : ∀ u, T'.absv u = T.absv u := fun u => by simp [Filling.absv, h]
  simp only [FO_ev, ha]

theorem offFO_congr_ev (T T' : FlEv n μ) (h : ∀ u, (T' u).1 = (T u).1) : offFO_ev T' = offFO_ev T := by
  ext u; simp [offFO_ev, FO_congr_ev T T' h u]

theorem mstp_of_soot_ev (la : SP) (T : FlEv la.len μ) (hT : T ∈ SP.SOOTL la μ.parts) : IsMSTP T := by
  have := Finset.mem_of_mem_filter _ hT
  simpa [MSTP] using this

theorem soot_of_mstp_ev (la : SP) (T T' : FlEv la.len μ) (hT : T ∈ SP.SOOTL la μ.parts)
    (hT' : IsMSTP T') (h : ∀ u, (T' u).1 = (T u).1) : T' ∈ SP.SOOTL la μ.parts := by
  have hM : T' ∈ SP.MSTPL la.len μ.parts := by simpa [SP.MSTPL, MSTP] using hT'
  by_cases hl : 0 < μ.parts.length
  · rw [lem_firstrow la μ.parts hl μ.strict] at hT ⊢
    refine ⟨hM, fun j hj => ?_⟩
    have := hT.2 j hj
    simpa [Filling.absv, h] using this
  · simp only [SP.SOOTL, SOOT, mem_filter]
    exact ⟨hM, fun u _ => absurd u.1.isLt (by omega)⟩

theorem can_fst_ev (T : FlEv n μ) (u : ClEv μ) : (can_ev T u).1 = (T u).1 := by
  unfold can_ev; split_ifs <;> rfl

theorem can_mem_ev (la : SP) (T : FlEv la.len μ) (hT : T ∈ SP.SOOTL la μ.parts) :
    can_ev T ∈ SP.SOOTL la μ.parts ∧ CanF_ev (can_ev T) := by
  have hM := mstp_of_soot_ev la T hT
  refine ⟨soot_of_mstp_ev la T _ hT (markchange_ev T _ hM (can_fst_ev T) ?_ ?_) (can_fst_ev T), ?_⟩
  · intro u hu; unfold can_ev; rw [ite_eq_right hu]
  · intro i h; unfold Filling.pr can_ev; split_ifs
    · rfl
    · exact hM.diag i h
  · intro u hu
    rw [FO_congr_ev T (can_ev T) (can_fst_ev T)] at hu
    unfold Filling.pr can_ev; rw [ite_eq_left hu]

theorem setMarks_fst_ev (c : FlEv n μ) (A : Finset (ClEv μ)) (u : ClEv μ) :
    (setMarks_ev c A u).1 = (c u).1 := by
  unfold setMarks_ev; split_ifs <;> rfl

theorem setMarks_mem_ev (la : SP) (c : FlEv la.len μ) (hc : c ∈ SP.SOOTL la μ.parts)
    (A : Finset (ClEv μ)) : setMarks_ev c A ∈ SP.SOOTL la μ.parts := by
  have hM := mstp_of_soot_ev la c hc
  refine soot_of_mstp_ev la c _ hc (markchange_ev c _ hM (setMarks_fst_ev c A) ?_ ?_)
    (setMarks_fst_ev c A)
  · intro u hu; unfold setMarks_ev; rw [ite_eq_right (by simp [offFO_ev, hu])]
  · intro i h; unfold Filling.pr setMarks_ev; rw [ite_eq_right (by simp [offFO_ev])]; exact hM.diag i h

theorem can_setMarks_ev (c : FlEv n μ) (hc : CanF_ev c) (A : Finset (ClEv μ)) :
    can_ev (setMarks_ev c A) = c := by
  funext u
  have hfo := FO_congr_ev c (setMarks_ev c A) (setMarks_fst_ev c A) u
  unfold can_ev
  by_cases hu : FO_ev c u
  · rw [ite_eq_left (hfo.mpr hu), setMarks_fst_ev]
    have := hc u hu
    unfold Filling.pr at this
    exact Prod.ext rfl this.symm
  · rw [ite_eq_right (fun h => hu (hfo.mp h))]
    unfold setMarks_ev; rw [ite_eq_right (by simp [offFO_ev, hu])]

theorem eq_setMarks_ev (la : SP) (T : FlEv la.len μ) (hT : T ∈ SP.SOOTL la μ.parts) :
    T = setMarks_ev (can_ev T) ((offFO_ev (can_ev T)).filter fun u => T.pr u = true) := by
  have hM := mstp_of_soot_ev la T hT
  have hoff := offFO_congr_ev T (can_ev T) (can_fst_ev T)
  funext u
  unfold setMarks_ev
  split_ifs with hu
  · rw [can_fst_ev]
    have : decide (u ∈ (offFO_ev (can_ev T)).filter fun u => T.pr u = true) = (T u).2 := by
      have hmem : u ∈ (offFO_ev (can_ev T)).filter (fun u => T.pr u = true) ↔ (T u).2 = true := by
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hu, h⟩⟩
      cases hp : (T u).2
      · exact decide_eq_false_iff_not.mpr (by rw [hmem, hp]; simp)
      · exact decide_eq_true_iff.mpr (by rw [hmem, hp])
    rw [this]
  · rw [hoff] at hu
    unfold can_ev
    split_ifs with hf
    · have h0 : u.2.val = 0 := by
        by_contra h0; exact hu (by simp [offFO_ev, hf, h0])
      obtain ⟨i, ⟨t, ht⟩⟩ := u
      simp only at h0; subst h0
      have := hM.diag i ht
      unfold Filling.pr at this
      exact Prod.ext rfl this
    · rfl

theorem setMarks_injOn_ev (c : FlEv n μ) :
    Set.InjOn (setMarks_ev c) ↑((offFO_ev c).powerset) := by
  intro A hA B hB hAB
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hA hB
  ext u
  by_cases hu : u ∈ offFO_ev c
  · have := congrArg Prod.snd (congrFun hAB u)
    unfold setMarks_ev at this
    rw [ite_eq_left hu, ite_eq_left hu] at this
    simpa using this
  · exact ⟨fun h => absurd (hA h) hu, fun h => absurd (hB h) hu⟩

open Classical in
/-- `|SOOT| = ∑_{canonical} 2^{#off-diagonal first occurrences}`. -/
theorem card_soot_ev (la μ : SP) :
    SP.sootCard la μ = ∑ c ∈ (SP.SOOTL la μ.parts).filter CanF_ev, 2 ^ (offFO_ev c).card := by
  unfold SP.sootCard
  rw [Finset.card_eq_sum_card_fiberwise (f := can_ev) (t := (SP.SOOTL la μ.parts).filter CanF_ev)
    (fun T hT => by have := can_mem_ev la T hT; simp [this.1, this.2])]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_filter] at hc
  have : (SP.SOOTL la μ.parts).filter (fun T => can_ev T = c) = (offFO_ev c).powerset.image (setMarks_ev c) := by
    ext T
    simp only [mem_filter, mem_image, mem_powerset]
    constructor
    · rintro ⟨hT, rfl⟩
      exact ⟨_, filter_subset _ _, (eq_setMarks_ev la T hT).symm⟩
    · rintro ⟨A, _, rfl⟩
      exact ⟨setMarks_mem_ev la c hc.1 A, can_setMarks_ev c hc.2 A⟩
  rw [this, card_image_of_injOn (setMarks_injOn_ev c), card_powerset]

/-! ### The paper's form of Lemma (canon)(b): single mark changes -/

open Classical in
/-- Change the mark at the cell `u`. -/
noncomputable def flip_ev (T : FlEv n μ) (u : ClEv μ) : FlEv n μ :=
  Function.update T u ((T u).1, !(T u).2)

open Classical in
theorem flip_fst_ev (T : FlEv n μ) (u v : ClEv μ) : (flip_ev T u v).1 = (T v).1 := by
  unfold flip_ev
  by_cases h : v = u
  · subst h; simp
  · rw [Function.update_of_ne h]

/-- Changing marks on off-diagonal first occurrences stays in `MST_P`. -/
theorem change_mstp_ev (T T' : FlEv n μ) (hT : IsMSTP T) (habs : ∀ u, (T' u).1 = (T u).1)
    (hoff : ∀ u, ¬ (FO_ev T u ∧ u.2.val ≠ 0) → T' u = T u) : IsMSTP T' := by
  refine markchange_ev T T' hT habs (fun u hu => by rw [hoff u (fun h => hu h.1)]) ?_
  intro i h
  have := hoff ⟨i, ⟨0, h⟩⟩ (fun h' => h'.2 rfl)
  unfold Filling.pr; rw [this]; exact hT.diag i h

open Classical in
theorem flip_off_ev (T : FlEv n μ) (u : ClEv μ) (hu : FO_ev T u ∧ u.2.val ≠ 0) (v : ClEv μ)
    (hv : ¬ (FO_ev T v ∧ v.2.val ≠ 0)) : flip_ev T u v = T v := by
  have : v ≠ u := fun h => hv (h ▸ hu)
  unfold flip_ev; rw [Function.update_of_ne this]

/-- (b), first claim: changing the mark of an off-diagonal first occurrence stays in `MST_P`. -/
theorem flip_mstp_ev (T : FlEv n μ) (hT : IsMSTP T) (u : ClEv μ) (hu : FO_ev T u)
    (h0 : u.2.val ≠ 0) : IsMSTP (flip_ev T u) :=
  change_mstp_ev T _ hT (flip_fst_ev T u) (flip_off_ev T u ⟨hu, h0⟩)

theorem can_off_ev (T : FlEv n μ) (hT : IsMSTP T) (u : ClEv μ)
    (hu : ¬ (FO_ev T u ∧ u.2.val ≠ 0)) : can_ev T u = T u := by
  unfold can_ev
  split_ifs with hf
  · have h0 : u.2.val = 0 := by by_contra h0; exact hu ⟨hf, h0⟩
    obtain ⟨i, ⟨t, ht⟩⟩ := u
    simp only at h0; subst h0
    have := hT.diag i ht
    unfold Filling.pr at this
    exact Prod.ext rfl this.symm
  · rfl

theorem can_canF_ev (T : FlEv n μ) : CanF_ev (can_ev T) := by
  intro u hu
  rw [FO_congr_ev T (can_ev T) (can_fst_ev T)] at hu
  unfold Filling.pr can_ev; simp [hu]

/-- (b), second claim: every `T` comes from exactly one canonical tableau by changing marks of
  off-diagonal first occurrences. -/
theorem canon_unique_ev (T : FlEv n μ) (hT : IsMSTP T) :
    ∃! c : FlEv n μ, IsMSTP c ∧ CanF_ev c ∧ (∀ u, (c u).1 = (T u).1) ∧
      ∀ u, ¬ (FO_ev T u ∧ u.2.val ≠ 0) → c u = T u := by
  refine ⟨can_ev T, ⟨change_mstp_ev T _ hT (can_fst_ev T) (can_off_ev T hT), can_canF_ev T,
    can_fst_ev T, can_off_ev T hT⟩, ?_⟩
  rintro c ⟨_, hc, habs, hoff⟩
  funext u
  by_cases hu : FO_ev T u ∧ u.2.val ≠ 0
  · have h1 := hc u ((FO_congr_ev T c habs u).mpr hu.1)
    unfold Filling.pr at h1
    unfold can_ev; simp only [hu.1, ite_true]
    exact Prod.ext (habs u) h1
  · rw [hoff u hu, can_off_ev T hT u hu]

open Classical in
/-- A set closed under single mark changes is closed under simultaneous ones. -/
theorem closed_ev (X : Finset (FlEv n μ))
    (hX : ∀ T ∈ X, ∀ u, FO_ev T u → u.2.val ≠ 0 → flip_ev T u ∈ X) :
    ∀ (k : ℕ) (T T' : FlEv n μ), T ∈ X → (∀ u, (T' u).1 = (T u).1) →
      (∀ u, ¬ (FO_ev T u ∧ u.2.val ≠ 0) → T' u = T u) →
      (univ.filter fun u => T' u ≠ T u).card = k → T' ∈ X := by
  intro k
  induction k with
  | zero =>
    intro T T' hT _ _ hk
    have : T' = T := by
      funext u
      by_contra hne
      have hmem : u ∈ univ.filter fun u => T' u ≠ T u := by simp [hne]
      rw [Finset.card_eq_zero.mp hk] at hmem
      simp at hmem
    rw [this]; exact hT
  | succ k ih =>
    intro T T' hT habs hoff hk
    obtain ⟨u, hu⟩ : ∃ u, u ∈ univ.filter fun u => T' u ≠ T u := by
      apply Finset.card_pos.mp; omega
    have hne : T' u ≠ T u := (mem_filter.mp hu).2
    have hfo : FO_ev T u ∧ u.2.val ≠ 0 := by
      by_contra h; exact hne (hoff u h)
    have hflip : flip_ev T u u = T' u := by
      unfold flip_ev; rw [Function.update_self]
      apply Prod.ext
      · exact (habs u).symm
      · have h2 : (T' u).2 ≠ (T u).2 := fun h2 => hne (Prod.ext (habs u) h2)
        show (!(T u).2) = (T' u).2
        revert h2
        cases (T u).2 <;> cases (T' u).2 <;> simp
    refine ih (flip_ev T u) T' (hX T hT u hfo.1 hfo.2) (fun v => by rw [habs, flip_fst_ev]) ?_ ?_
    · intro v hv
      rw [FO_congr_ev T (flip_ev T u) (flip_fst_ev T u)] at hv
      by_cases hvu : v = u
      · subst hvu; exact hflip.symm
      · rw [hoff v hv]; unfold flip_ev; rw [Function.update_of_ne hvu]
    · have : (univ.filter fun v => T' v ≠ flip_ev T u v) =
          (univ.filter fun v => T' v ≠ T v).erase u := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hvu : v = u
        · subst hvu; simp [hflip]
        · unfold flip_ev; rw [Function.update_of_ne hvu]; simp [hvu]
      rw [this, Finset.card_erase_of_mem hu, hk]; rfl

theorem eq_setMarks_mstp_ev (T : FlEv n μ) (hM : IsMSTP T) :
    T = setMarks_ev (can_ev T) ((offFO_ev (can_ev T)).filter fun u => T.pr u = true) := by
  have hoff := offFO_congr_ev T (can_ev T) (can_fst_ev T)
  funext u
  unfold setMarks_ev
  split_ifs with hu
  · rw [can_fst_ev]
    have : decide (u ∈ (offFO_ev (can_ev T)).filter fun u => T.pr u = true) = (T u).2 := by
      have hmem : u ∈ (offFO_ev (can_ev T)).filter (fun u => T.pr u = true) ↔ (T u).2 = true := by
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hu, h⟩⟩
      cases hp : (T u).2
      · exact decide_eq_false_iff_not.mpr (by rw [hmem, hp]; simp)
      · exact decide_eq_true_iff.mpr (by rw [hmem, hp])
    rw [this]
  · rw [hoff] at hu
    exact (can_off_ev T hM u (by simpa [offFO_ev] using hu)).symm

open Classical in
/-- (b), third claim: `|X| = ∑_{T ∈ X canonical} 2^{f(T)}` for every set `X ⊆ MST_P(μ, n)` closed
  under changing the mark of an off-diagonal first occurrence. -/
theorem card_closed_ev (X : Finset (FlEv n μ)) (hM : ∀ T ∈ X, IsMSTP T)
    (hX : ∀ T ∈ X, ∀ u, FO_ev T u → u.2.val ≠ 0 → flip_ev T u ∈ X) :
    X.card = ∑ c ∈ X.filter CanF_ev, 2 ^ (offFO_ev c).card := by
  have hcl : ∀ T ∈ X, ∀ T', (∀ u, (T' u).1 = (T u).1) →
      (∀ u, ¬ (FO_ev T u ∧ u.2.val ≠ 0) → T' u = T u) → T' ∈ X :=
    fun T hT T' h1 h2 => closed_ev X hX _ T T' hT h1 h2 rfl
  rw [Finset.card_eq_sum_card_fiberwise (f := can_ev) (t := X.filter CanF_ev)
    (fun T hT => by
      have h1 := hcl T hT (can_ev T) (can_fst_ev T) (can_off_ev T (hM T hT))
      have h2 := can_canF_ev T
      simp [h1, h2])]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_filter] at hc
  have : X.filter (fun T => can_ev T = c) = (offFO_ev c).powerset.image (setMarks_ev c) := by
    ext T
    simp only [mem_filter, mem_image, mem_powerset]
    constructor
    · rintro ⟨hT, rfl⟩
      exact ⟨_, filter_subset _ _, (eq_setMarks_mstp_ev T (hM T hT)).symm⟩
    · rintro ⟨A, _, rfl⟩
      refine ⟨hcl c hc.1 _ (setMarks_fst_ev c A) ?_, can_setMarks_ev c hc.2 A⟩
      intro u hu
      unfold setMarks_ev
      rw [ite_eq_right (by simpa [offFO_ev] using hu)]
  rw [this, card_image_of_injOn (setMarks_injOn_ev c), card_powerset]

/-- `SOOT(λ/μ)` is closed under changing the mark of an off-diagonal first occurrence. -/
theorem soot_closed_ev (la : SP) (T : FlEv la.len μ) (hT : T ∈ SP.SOOTL la μ.parts)
    (u : ClEv μ) (hu : FO_ev T u) (h0 : u.2.val ≠ 0) : flip_ev T u ∈ SP.SOOTL la μ.parts :=
  soot_of_mstp_ev la T _ hT (flip_mstp_ev T (mstp_of_soot_ev la T hT) u hu h0) (flip_fst_ev T u)

/-! ### List tableaux -/


theorem length_filter_mono_ev {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x → q x) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    by_cases hp : p a <;> by_cases hq : q a <;> simp_all <;> omega

theorem length_filter_lt_ev {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x → q x)
    (a : α) (ha : a ∈ l) (hpa : p a = false) (hqa : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hmono := length_filter_mono_ev l p q (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hb := h b (List.mem_cons_self ..)
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [List.filter_cons, hpa, hqa, ite_true, Bool.false_eq_true, ite_false,
        List.length_cons]
      omega
    · have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ha'
      by_cases hp : p b <;> by_cases hq : q b <;> simp_all

/-- `c` is read weakly before `c'`. -/
theorem readPos_le_ev (cs : List (ℕ × ℕ)) (c c' : ℕ × ℕ) (h : c'.1 < c.1 ∨ (c.1 = c'.1 ∧ c.2 ≤ c'.2)) :
    readPos cs c ≤ readPos cs c' := by
  unfold readPos
  apply length_filter_mono_ev
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

/-- `c'` (a cell of `cs`) is read strictly before `c`. -/
theorem readPos_lt_ev (cs : List (ℕ × ℕ)) (c c' : ℕ × ℕ) (hc' : c' ∈ cs)
    (h : c.1 < c'.1 ∨ (c'.1 = c.1 ∧ c'.2 < c.2)) :
    readPos cs c' < readPos cs c := by
  unfold readPos
  apply length_filter_lt_ev _ _ _ _ c' hc'
  · simp
  · simp only [decide_eq_true_eq]; omega
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega

theorem mem_cellsOf_ev (T : STab) (e : (ℕ × ℕ) × ML) :
    e ∈ cellsOf T ↔ ∃ i t, i < T.length ∧ t < (T.getD i []).length ∧
      e = ((i, i + t), (T.getD i []).getD t (0, false)) := by
  unfold cellsOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨i, hi, ⟨x, k⟩, hx, rfl⟩
    simp only at hx ⊢
    have hk : k < (T.getD i []).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    refine ⟨i, k, hi, hk, ?_⟩
    rw [List.getD_eq_getElem?_getD, hx]; rfl
  · rintro ⟨i, t, hi, ht, rfl⟩
    refine ⟨i, hi, ((T.getD i []).getD t (0, false), t), ?_, rfl⟩
    have ht' : t < (T[i]?.getD []).length := by simpa [List.getD_eq_getElem?_getD] using ht
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']

variable {n : ℕ} {μ : SP}

/-- The list tableau `T` represents the filling `F`. -/
structure Rep_ev (T : STab) (F : Filling n μ.parts.length (fun i => μ.parts.get i)) : Prop where
  shape : shapeOf T = μ.parts
  ent : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i),
    (T.getD u.1.val []).getD u.2.val (0, false) = (F.absv u, F.pr u)

theorem Rep_ev.len_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)} (h : Rep_ev T F) :
    T.length = μ.parts.length := by rw [← h.shape]; simp [shapeOf]

theorem Rep_ev.rowlen_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)} (h : Rep_ev T F)
    (i : ℕ) (hi : i < μ.parts.length) : (T.getD i []).length = μ.parts.get ⟨i, hi⟩ := by
  have hl := h.len_ev
  have := congrArg (fun l => l[i]?) h.shape
  simp only [shapeOf, List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using this

theorem Rep_ev.mem_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)} (h : Rep_ev T F)
    (e : (ℕ × ℕ) × ML) : e ∈ cellsOf T ↔
      ∃ u : Cell μ.parts.length (fun i => μ.parts.get i),
        e = ((u.1.val, u.1.val + u.2.val), (F.absv u, F.pr u)) := by
  rw [mem_cellsOf_ev]
  constructor
  · rintro ⟨i, t, hi, ht, rfl⟩
    have hi' : i < μ.parts.length := by rw [← h.len_ev]; exact hi
    rw [h.rowlen_ev i hi'] at ht
    refine ⟨⟨⟨i, hi'⟩, ⟨t, ht⟩⟩, ?_⟩
    rw [← h.ent]
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.val, u.2.val, by rw [h.len_ev]; exact u.1.isLt, by
      rw [h.rowlen_ev _ u.1.isLt]; exact u.2.isLt, ?_⟩
    rw [h.ent]

theorem Rep_ev.fo_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)} (h : Rep_ev T F)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (∀ f ∈ cellsOf T, f.2.1 = F.absv u →
      readPos ((cellsOf T).map (·.1)) (u.1.val, u.1.val + u.2.val) ≤
        readPos ((cellsOf T).map (·.1)) f.1) ↔ FO_ev F u := by
  constructor
  · intro H v hv hp
    have hf := H ((v.1.val, v.1.val + v.2.val), (F.absv v, F.pr v)) ((h.mem_ev _).mpr ⟨v, rfl⟩) hv
    have hlt := readPos_lt_ev ((cellsOf T).map (·.1)) (u.1.val, u.1.val + u.2.val)
      (v.1.val, v.1.val + v.2.val)
      (List.mem_map.mpr ⟨_, (h.mem_ev _).mpr ⟨v, rfl⟩, rfl⟩) (by unfold Prec_ev at hp; simp only; omega)
    simp only at hf
    omega
  · intro hfo f hf hfa
    obtain ⟨v, rfl⟩ := (h.mem_ev f).mp hf
    have := hfo v hfa
    unfold Prec_ev at this
    apply readPos_le_ev
    simp only
    omega


theorem Rep_ev.unique_ev {T T' : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) (h' : Rep_ev T' F) : T = T' := by
  apply List.ext_getElem (by rw [h.len_ev, h'.len_ev])
  intro i hi hi'
  have hil : i < μ.parts.length := by rw [← h.len_ev]; exact hi
  have r1 := h.rowlen_ev i hil
  have r2 := h'.rowlen_ev i hil
  rw [List.getD_eq_getElem _ _ hi] at r1
  rw [List.getD_eq_getElem _ _ hi'] at r2
  apply List.ext_getElem (by rw [r1, r2])
  intro t ht ht'
  have e1 := h.ent ⟨⟨i, hil⟩, ⟨t, (by rw [← r1]; exact ht : t < μ.parts.get ⟨i, hil⟩)⟩⟩
  have e2 := h'.ent ⟨⟨i, hil⟩, ⟨t, (by rw [← r1]; exact ht : t < μ.parts.get ⟨i, hil⟩)⟩⟩
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at e1 e2
  rw [e1, e2]

theorem Rep_ev.range_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n := by
  intro row hrow e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
  have hil : i < μ.parts.length := by rw [← h.len_ev]; exact hi
  have r1 := h.rowlen_ev i hil
  rw [List.getD_eq_getElem _ _ hi] at r1
  have e1 := h.ent ⟨⟨i, hil⟩, ⟨t, (by rw [← r1]; exact ht : t < μ.parts.get ⟨i, hil⟩)⟩⟩
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ht] at e1
  rw [e1]
  have := (F ⟨⟨i, hil⟩, ⟨t, (by rw [← r1]; exact ht : t < μ.parts.get ⟨i, hil⟩)⟩⟩).1.isLt
  simp only [Filling.absv]; omega

theorem Rep_ev.toFilling_eq_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) (hn : 0 < n) : toFilling n hn μ.parts T = F := by
  funext u
  have hil := u.1.isLt
  have r1 := h.rowlen_ev u.1.val hil
  have hlt : u.2.val < (T.getD u.1.val []).length := by rw [r1]; exact u.2.isLt
  have e1 := h.ent u
  have e2 : (T.getD u.1.val []).getD u.2.val (1, false) = (F.absv u, F.pr u) := by
    rw [List.getD_eq_getElem _ _ hlt]; rw [List.getD_eq_getElem _ _ hlt] at e1; exact e1
  apply Prod.ext
  · apply Fin.ext
    show ((((T.getD u.1.val []).getD u.2.val (1, false)).1 - 1) % n) = (F u).1.val
    rw [e2]; simp only [Filling.absv]; rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (F u).1.isLt]
  · show ((T.getD u.1.val []).getD u.2.val (1, false)).2 = (F u).2
    rw [e2]; rfl

theorem rep_ofFilling_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) :
    Rep_ev (ofFilling μ.parts F) F := by
  constructor
  · simp [shapeOf, ofFilling, List.map_ofFn, Function.comp_def]
  · intro u
    simp [ofFilling, List.getD_eq_getElem?_getD]

theorem shape_rowlen_ev (T : STab) (l : List ℕ) (hs : shapeOf T = l) (i : ℕ) (hi : i < l.length) :
    (T.getD i []).length = l.get ⟨i, hi⟩ := by
  have hl : T.length = l.length := by rw [← hs]; simp [shapeOf]
  have := congrArg (fun l => l[i]?) hs
  simp only [shapeOf, List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem _ _ (by omega)]; simpa using this

theorem rep_of_mstp_ev (hn : 0 < n) (T : STab) (hs : shapeOf T = μ.parts)
    (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) : Rep_ev T (toFilling n hn μ.parts T) := by
  have hl : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
  refine ⟨hs, fun u => ?_⟩
  have hil := u.1.isLt
  have hi : u.1.val < T.length := by omega
  have r1 := shape_rowlen_ev T μ.parts hs u.1.val hil
  have hlt : u.2.val < (T.getD u.1.val []).length := by rw [r1]; exact u.2.isLt
  have hmem := hr _ (getD_mem T [] _ hi) _ (getD_mem _ (0, false) _ hlt)
  unfold Filling.absv Filling.pr toFilling
  simp only
  rw [List.getD_eq_getElem _ _ hlt] at hmem ⊢
  rw [List.getD_eq_getElem _ _ hlt]
  apply Prod.ext
  · simp only
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rfl

theorem Rep_ev.inj_ev {T : STab} {F G : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) (h' : Rep_ev T G) : F = G := by
  funext u
  have e := (h.ent u).symm.trans (h'.ent u)
  simp only [Prod.mk.injEq, Filling.absv, Filling.pr, Nat.add_right_cancel_iff] at e
  exact Prod.ext (Fin.ext e.1) e.2

/-- **Lemma (lem:canon)(a)** in the `Filling` world: diagonal cells are first occurrences. -/
theorem diag_fo_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (hF : IsMSTP F)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) (hu : u.2.val = 0) : FO_ev F u := by
  intro v hv hp
  obtain ⟨i, ⟨t, ht⟩⟩ := u
  obtain ⟨i', ⟨t', ht'⟩⟩ := v
  simp only at hu; subst hu
  unfold Prec_ev at hp
  simp only at hp
  rcases hp with hp | hp
  · have hlt := SP.part_lt μ (i := i.val) (j := i'.val) hp i'.isLt
    rw [part_eq_get μ i', part_eq_get μ i] at hlt
    have hti : t' < μ.parts.get i := by have : t' < μ.parts.get i' := ht'; omega
    have c1 := diag_chain μ F hF (i'.val - i.val) i i' t' hti ht' (by omega)
    have c2 := row_abs_mono_ev F hF i t' 0 ht (by simpa using hti)
    simp only [zero_add] at c2
    omega
  · omega

theorem canon_iff_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) : IsCanonical T ↔ CanF_ev F := by
  unfold IsCanonical CanF_ev
  dsimp only
  constructor
  · intro H u hu
    exact H _ ((h.mem_ev _).mpr ⟨u, rfl⟩) ((h.fo_ev u).mpr hu)
  · intro H e he hfirst
    obtain ⟨u, rfl⟩ := (h.mem_ev e).mp he
    exact H u ((h.fo_ev u).mp hfirst)

theorem fo_inj_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (u v : Cell μ.parts.length (fun i => μ.parts.get i)) (hu : FO_ev F u) (hv : FO_ev F v)
    (h : F.absv u = F.absv v) : u = v := by
  have a := hu v h.symm
  have b := hv u h
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := u
  obtain ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩ := v
  unfold Prec_ev at a b
  simp only at a b
  obtain rfl : i = i' := by omega
  obtain rfl : t = t' := by omega
  rfl

theorem fOff_eq_ev {T : STab} {F : Filling n μ.parts.length (fun i => μ.parts.get i)}
    (h : Rep_ev T F) : fOff T = (offFO_ev F).card := by
  classical
  unfold fOff
  dsimp only
  rw [← List.card_toFinset]
  have key : ∀ u : Cell μ.parts.length (fun i => μ.parts.get i),
      (((cellsOf T).all fun f => f.2.1 != F.absv u || decide (readPos ((cellsOf T).map (·.1))
          (u.1.val, u.1.val + u.2.val) ≤ readPos ((cellsOf T).map (·.1)) f.1)) &&
        (u.1.val != u.1.val + u.2.val)) = true ↔ FO_ev F u ∧ u.2.val ≠ 0 := by
    intro u
    rw [← h.fo_ev u]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨H, hne⟩
      exact ⟨fun f hf hfa => (H f hf).resolve_left (by simpa using hfa), by omega⟩
    · rintro ⟨H, hne⟩
      refine ⟨fun f hf => ?_, by omega⟩
      by_cases hfa : f.2.1 = F.absv u
      · exact Or.inr (H f hf hfa)
      · exact Or.inl hfa
  have : (((cellsOf T).filter fun e =>
      ((cellsOf T).all fun f => f.2.1 != e.2.1 ||
        decide (readPos ((cellsOf T).map (·.1)) e.1 ≤ readPos ((cellsOf T).map (·.1)) f.1)) &&
        e.1.1 != e.1.2).map (·.2.1)).toFinset = (offFO_ev F).image F.absv := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, mem_image]
    constructor
    · rintro ⟨e, ⟨he, hp⟩, rfl⟩
      obtain ⟨u, rfl⟩ := (h.mem_ev e).mp he
      refine ⟨u, ?_, rfl⟩
      have := (key u).mp hp
      simp [offFO_ev, this.1, this.2]
    · rintro ⟨u, hu, rfl⟩
      simp only [offFO_ev, mem_filter, mem_univ, true_and] at hu
      exact ⟨_, ⟨(h.mem_ev _).mpr ⟨u, rfl⟩, (key u).mpr hu⟩, rfl⟩
  rw [this, card_image_of_injOn]
  intro u hu v hv huv
  simp only [offFO_ev, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
  exact fo_inj_ev F u v hu.1 hv.1 huv

theorem lem_canon_a_ev (n : ℕ) (μ : SP) :
    ∀ T, InMSTP n μ.parts T → ∀ e ∈ cellsOf T, e.1.1 = e.1.2 →
      ∀ f ∈ cellsOf T, f.2.1 = e.2.1 →
        readPos ((cellsOf T).map (·.1)) e.1 ≤ readPos ((cellsOf T).map (·.1)) f.1 := by
  rintro T ⟨hn, hs, hr, hM⟩ e he hd f hf hfe
  have hR := rep_of_mstp_ev hn T hs hr
  have hM' : IsMSTP (toFilling n hn μ.parts T) := by simpa [SP.MSTPL, MSTP] using hM
  obtain ⟨u, rfl⟩ := (hR.mem_ev e).mp he
  simp only at hd hfe ⊢
  exact (hR.fo_ev u).mpr (diag_fo_ev _ hM' u (by omega)) f hf hfe

theorem lem_canon_b_ev (la μ : SP) :
    ∃ C : Finset STab, (∀ T ∈ C, InSOOT la μ.parts T ∧ IsCanonical T) ∧
      (∀ T, InSOOT la μ.parts T → IsCanonical T → T ∈ C) ∧
      SP.sootCard la μ = ∑ T ∈ C, 2 ^ fOff T := by
  classical
  refine ⟨((SP.SOOTL la μ.parts).filter CanF_ev).image (ofFilling μ.parts), ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hT
    rw [mem_filter] at hF
    have hR := rep_ofFilling_ev F
    exact ⟨⟨hR.shape, hR.range_ev, fun hn => by rw [hR.toFilling_eq_ev hn]; exact hF.1⟩,
      (canon_iff_ev hR).mpr hF.2⟩
  · rintro T ⟨hs, hr, hS⟩ hc
    by_cases hn : 0 < la.len
    · have hR := rep_of_mstp_ev hn T hs hr
      exact mem_image.mpr ⟨toFilling la.len hn μ.parts T,
        mem_filter.mpr ⟨hS hn, (canon_iff_ev hR).mp hc⟩, (hR.unique_ev (rep_ofFilling_ev _)).symm⟩
    · have hμ : μ.parts.length = 0 := by
        by_contra h0
        have h0' : 0 < μ.parts.length := by omega
        have hl : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
        have r1 := shape_rowlen_ev T μ.parts hs 0 h0'
        have hp := μ.pos _ (List.get_mem μ.parts ⟨0, h0'⟩)
        have := hr _ (getD_mem T [] 0 (by omega)) _ (getD_mem _ (0, false) 0 (by omega))
        omega
      let F : Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
        fun u => absurd u.1.isLt (by omega)
      have hR : Rep_ev T F := ⟨hs, fun u => absurd u.1.isLt (by omega)⟩
      refine mem_image.mpr ⟨F, mem_filter.mpr ⟨?_, fun u => absurd u.1.isLt (by omega)⟩,
        (hR.unique_ev (rep_ofFilling_ev _)).symm⟩
      simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun u => absurd u.1.isLt (by omega)⟩ <;>
        exact fun i => absurd i.isLt (by omega)
  · rw [card_soot_ev, sum_image]
    · refine sum_congr rfl fun F _ => ?_
      rw [fOff_eq_ev (rep_ofFilling_ev F)]
    · intro F _ G _ hFG
      have hG := rep_ofFilling_ev G
      rw [← hFG] at hG
      exact (rep_ofFilling_ev F).inj_ev hG

end CanonEv

open Classical in
/-- **Lemma (lem:canon).**
  (a) Every diagonal cell is the first occurrence of its letter.
  (b) Changing the mark of an off-diagonal first occurrence stays in `MST_P(μ, n)` and keeps
  `|T|`; every `T` is obtained in exactly one way from a canonical tableau by such changes;
  hence `|X| = ∑_{T ∈ X^can} 2^{f(T)}` for every set `X` closed under these changes. `SOOT(λ/μ)`
  is such a set, which gives the last clause (stated for list tableaux, with `fOff`). -/
theorem lem_canon (la μ : SP) (h : μ.Subset la) :
    (∀ T, InMSTP la.len μ.parts T → ∀ e ∈ cellsOf T, e.1.1 = e.1.2 →
      ∀ f ∈ cellsOf T, f.2.1 = e.2.1 →
        readPos ((cellsOf T).map (·.1)) e.1 ≤ readPos ((cellsOf T).map (·.1)) f.1) ∧
    (∀ (n : ℕ) (T : CanonEv.FlEv n μ), IsMSTP T → ∀ u, CanonEv.FO_ev T u → u.2.val ≠ 0 →
      IsMSTP (CanonEv.flip_ev T u) ∧ ∀ v, (CanonEv.flip_ev T u v).1 = (T v).1) ∧
    (∀ (n : ℕ) (T : CanonEv.FlEv n μ), IsMSTP T →
      ∃! c : CanonEv.FlEv n μ, IsMSTP c ∧ CanonEv.CanF_ev c ∧ (∀ u, (c u).1 = (T u).1) ∧
        ∀ u, ¬ (CanonEv.FO_ev T u ∧ u.2.val ≠ 0) → c u = T u) ∧
    (∀ (n : ℕ) (X : Finset (CanonEv.FlEv n μ)), (∀ T ∈ X, IsMSTP T) →
      (∀ T ∈ X, ∀ u, CanonEv.FO_ev T u → u.2.val ≠ 0 → CanonEv.flip_ev T u ∈ X) →
      X.card = ∑ c ∈ X.filter CanonEv.CanF_ev, 2 ^ (CanonEv.offFO_ev c).card) ∧
    (∀ T ∈ SP.SOOTL la μ.parts, ∀ u, CanonEv.FO_ev T u → u.2.val ≠ 0 →
      CanonEv.flip_ev T u ∈ SP.SOOTL la μ.parts) ∧
    (∃ C : Finset STab, (∀ T ∈ C, InSOOT la μ.parts T ∧ IsCanonical T) ∧
      (∀ T, InSOOT la μ.parts T → IsCanonical T → T ∈ C) ∧
      SP.sootCard la μ = ∑ T ∈ C, 2 ^ fOff T) :=
  ⟨fun T hT => CanonEv.lem_canon_a_ev la.len μ T hT,
    fun _ T hT u hu h0 => ⟨CanonEv.flip_mstp_ev T hT u hu h0, CanonEv.flip_fst_ev T u⟩,
    fun _ T hT => CanonEv.canon_unique_ev T hT,
    fun _ X hM hX => CanonEv.card_closed_ev X hM hX,
    fun T hT u hu h0 => CanonEv.soot_closed_ev la T hT u hu h0,
    CanonEv.lem_canon_b_ev la μ⟩

/-- Standardization `st(T)` of a marked tableau, as rows of labels `1..|μ|`. -/
def stdRows (T : STab) : OTab := rowsOf (stdMarked (cellsOf T)) T.length

/-- Standard shifted evacuation `ev(S)` of a standard shifted tableau `S` on `[M]`: Worley's
  evacuation with `n = M` (all letters distinct, so the canonical form is unprimed). -/
def evStd (S : OTab) : OTab :=
  absRows (shiftedEvac (S.map List.length).sum (unprimedSTab S))

/-! ### Standardization of marked tableaux (helpers for `lem_evacinv`) -/

namespace StdEv

/-! #### `stdRows` as rows of ranks -/

theorem flatMap_single_ev {α : Type*} (n i : ℕ) (hi : i < n) (L : List α) :
    (List.range n).flatMap (fun i' => if i' = i then L else []) = L := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i = n
    · subst h
      have : (List.range i).flatMap (fun i' => if i' = i then L else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        simp only [List.mem_range] at hx
        simp only [show x ≠ i by omega, ↓reduceIte]
      rw [this]; simp
    · rw [ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show n ≠ i by omega,
        ↓reduceIte]

/-- The cells of row `i`, with entries. -/
def rowCells_ev (T : STab) (i : ℕ) : List ((ℕ × ℕ) × ML) :=
  ((T.getD i []).zipIdx).map fun e => ((i, i + e.2), e.1)

theorem cellsOf_eq_ev (T : STab) : cellsOf T = (List.range T.length).flatMap (rowCells_ev T) := rfl

theorem rowCells_len_ev (T : STab) (i : ℕ) : (rowCells_ev T i).length = (T.getD i []).length := by
  simp [rowCells_ev]

theorem rowCells_get_ev (T : STab) (i t : ℕ) (ht : t < (T.getD i []).length) :
    (rowCells_ev T i)[t]'(by rw [rowCells_len_ev]; exact ht) =
      ((i, i + t), (T.getD i []).getD t (0, false)) := by
  rw [List.getD_eq_getElem _ _ ht]
  simp [rowCells_ev]

theorem rowsOf_map_ev {β : Type*} (T : STab) (g : (ℕ × ℕ) × ML → β) :
    rowsOf ((cellsOf T).map fun e => (e.1, g e)) T.length =
      (List.range T.length).map fun i => (rowCells_ev T i).map g := by
  unfold rowsOf
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hf : ((cellsOf T).map (fun e => (e.1, g e))).filter (fun e => decide (e.1.1 = i)) =
      (rowCells_ev T i).map (fun e => (e.1, g e)) := by
    rw [cellsOf_eq_ev, List.map_flatMap, List.filter_flatMap]
    have : ∀ i', ((rowCells_ev T i').map (fun e => (e.1, g e))).filter
        (fun e => decide (e.1.1 = i)) =
        if i' = i then (rowCells_ev T i).map (fun e => (e.1, g e)) else [] := by
      intro i'
      split_ifs with h
      · subst h
        rw [List.filter_eq_self]
        intro e he
        simp only [rowCells_ev, List.map_map, List.mem_map] at he
        obtain ⟨x, -, rfl⟩ := he
        simp
      · rw [List.filter_eq_nil_iff]
        intro e he
        simp only [rowCells_ev, List.map_map, List.mem_map] at he
        obtain ⟨x, -, rfl⟩ := he
        simpa using h
    simp only [this]
    exact flatMap_single_ev _ _ hi _
  rw [hf, List.mergeSort_of_pairwise, List.map_map]
  · apply List.map_congr_left; intro e _; rfl
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [rowCells_ev, List.map_map, List.getElem_map, List.getElem_zipIdx,
      Function.comp_apply, decide_eq_true_eq]
    omega

/-- The standardization order on cells: by marked value; equal unprimed letters in reading
  order, equal primed letters in reverse reading order. -/
def ltS_ev (cs : List (ℕ × ℕ)) (f e : (ℕ × ℕ) × ML) : Prop :=
  mcode f.2 < mcode e.2 ∨ (mcode f.2 = mcode e.2 ∧
    (if e.2.2 then readPos cs f.1 > readPos cs e.1 else readPos cs f.1 < readPos cs e.1))

instance (cs : List (ℕ × ℕ)) (f e : (ℕ × ℕ) × ML) : Decidable (ltS_ev cs f e) := by
  unfold ltS_ev; infer_instance

/-- Rank of a cell in the standardization order. -/
def rkS_ev (C : List ((ℕ × ℕ) × ML)) (e : (ℕ × ℕ) × ML) : ℕ :=
  (C.filter fun f => decide (ltS_ev (C.map (·.1)) f e)).length

theorem stdMarked_eq_ev (C : List ((ℕ × ℕ) × ML)) :
    stdMarked C = C.map fun e => (e.1, 1 + rkS_ev C e) := rfl

theorem stdRows_eq_ev (T : STab) :
    stdRows T = (List.range T.length).map fun i =>
      (rowCells_ev T i).map fun e => 1 + rkS_ev (cellsOf T) e := by
  unfold stdRows
  rw [stdMarked_eq_ev, rowsOf_map_ev]

theorem stdRows_row_ev (T : STab) (i : ℕ) :
    (stdRows T).getD i [] = (rowCells_ev T i).map fun e => 1 + rkS_ev (cellsOf T) e := by
  rw [stdRows_eq_ev]
  by_cases hi : i < T.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have : rowCells_ev T i = [] := by
      simp [rowCells_ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : T.length ≤ i)]
    simp [List.getD_eq_getElem?_getD, hi, this]

theorem stdRows_len_ev (T : STab) (i : ℕ) :
    ((stdRows T).getD i []).length = (T.getD i []).length := by
  rw [stdRows_row_ev, List.length_map, rowCells_len_ev]

theorem stdRows_getD_ev (T : STab) (i t : ℕ) (ht : t < (T.getD i []).length) :
    ((stdRows T).getD i []).getD t 0 =
      1 + rkS_ev (cellsOf T) ((i, i + t), (T.getD i []).getD t (0, false)) := by
  rw [stdRows_row_ev, List.getD_eq_getElem _ _ (by simpa [rowCells_len_ev] using ht),
    List.getElem_map, rowCells_get_ev T i t ht]

theorem stdRows_shape_ev (T : STab) : shapeOf (stdRows T) = shapeOf T := by
  rw [stdRows_eq_ev]
  apply List.ext_getElem (by simp [shapeOf])
  intro i h1 h2
  have hi : i < T.length := by simpa [shapeOf] using h2
  simp [shapeOf, rowCells_len_ev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem stdRows_flatten_ev (T : STab) :
    (stdRows T).flatten = (cellsOf T).map fun e => 1 + rkS_ev (cellsOf T) e := by
  have : ∀ g : (ℕ × ℕ) × ML → ℕ,
      ((List.range T.length).map fun i => (rowCells_ev T i).map g).flatten = (cellsOf T).map g := by
    intro g
    rw [cellsOf_eq_ev, List.map_flatMap, List.flatMap_def]
  rw [stdRows_eq_ev, this]

/-! #### Properties of the ranks -/

theorem code_inj_ev (a b : ℕ) (p q : Bool) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : code a p = code b q) :
    a = b ∧ p = q := by
  cases p <;> cases q <;> simp [code] at h ⊢ <;> omega

/-- All letters are positive. -/
def PosC_ev (C : List ((ℕ × ℕ) × ML)) : Prop := ∀ e ∈ C, 1 ≤ e.2.1

theorem ltS_trans_ev (cs : List (ℕ × ℕ)) (x f e : (ℕ × ℕ) × ML) (hx : 1 ≤ x.2.1) (hf : 1 ≤ f.2.1)
    (he : 1 ≤ e.2.1) (h1 : ltS_ev cs x f) (h2 : ltS_ev cs f e) : ltS_ev cs x e := by
  unfold ltS_ev at *
  rcases h1 with h1 | ⟨h1, h1'⟩
  · rcases h2 with h2 | ⟨h2, -⟩
    · left; omega
    · left; omega
  · rcases h2 with h2 | ⟨h2, h2'⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have := (code_inj_ev _ _ _ _ hf he h2).2
      rw [this] at h1'
      split_ifs at h1' h2' ⊢ <;> omega

theorem ltS_irrefl_ev (cs : List (ℕ × ℕ)) (e : (ℕ × ℕ) × ML) : ¬ ltS_ev cs e e := by
  unfold ltS_ev
  intro h
  rcases h with h | ⟨-, h⟩
  · omega
  · split_ifs at h <;> omega

theorem rk_lt_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (f e : (ℕ × ℕ) × ML) (hf : f ∈ C)
    (he : 1 ≤ e.2.1) (h : ltS_ev (C.map (·.1)) f e) : rkS_ev C f < rkS_ev C e := by
  unfold rkS_ev
  apply CanonEv.length_filter_lt_ev _ _ _ _ f hf
  · simpa using ltS_irrefl_ev _ f
  · simpa using h
  · intro x hx hxf
    simp only [decide_eq_true_eq] at hxf ⊢
    exact ltS_trans_ev _ x f e (hpos x hx) (hpos f hf) he hxf h

theorem rk_lt_len_ev (C : List ((ℕ × ℕ) × ML)) (e : (ℕ × ℕ) × ML) (he : e ∈ C) :
    rkS_ev C e < C.length := by
  unfold rkS_ev
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨e, he, by simpa using ltS_irrefl_ev _ e⟩

theorem cells_coord_ev (T : STab) (e f : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T)
    (h : e.1 = f.1) : e = f := by
  obtain ⟨i, t, -, -, rfl⟩ := (CanonEv.mem_cellsOf_ev T e).mp he
  obtain ⟨i', t', -, -, rfl⟩ := (CanonEv.mem_cellsOf_ev T f).mp hf
  simp only [Prod.mk.injEq] at h
  obtain rfl : i = i' := h.1
  obtain rfl : t = t' := by omega
  rfl

theorem nodup_cellsOf_ev (T : STab) : (cellsOf T).Nodup := by
  rw [cellsOf_eq_ev, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · apply List.Nodup.map
    · intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2 (by omega)
    · apply List.Nodup.of_map Prod.snd
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' ..
  · apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b)
    · intro a b _ _ hab x hxa hxb
      simp only [rowCells_ev, List.mem_map] at hxa hxb
      obtain ⟨e, -, rfl⟩ := hxa
      obtain ⟨e', -, he⟩ := hxb
      simp only [Prod.mk.injEq] at he
      exact hab he.1.1.symm
    · exact List.nodup_range

theorem cells_len_ev (T : STab) : (cellsOf T).length = (shapeOf T).sum := by
  rw [cellsOf_eq_ev, List.length_flatMap]
  congr 1
  apply List.ext_getElem (by simp [shapeOf])
  intro i h1 h2
  have hi : i < T.length := by simpa using h1
  simp [shapeOf, rowCells_len_ev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem ltS_total_ev (T : STab) (hpos : PosC_ev (cellsOf T)) (e f : (ℕ × ℕ) × ML)
    (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T) (hne : e ≠ f) :
    ltS_ev ((cellsOf T).map (·.1)) e f ∨ ltS_ev ((cellsOf T).map (·.1)) f e := by
  have hec : e.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨e, he, rfl⟩
  have hfc : f.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨f, hf, rfl⟩
  unfold ltS_ev
  rcases Nat.lt_trichotomy (mcode e.2) (mcode f.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · have hm := (code_inj_ev _ _ _ _ (hpos e he) (hpos f hf) h).2
    have hc : e.1 ≠ f.1 := fun hh => hne (cells_coord_ev T e f he hf hh)
    have hrp : readPos ((cellsOf T).map (·.1)) e.1 < readPos ((cellsOf T).map (·.1)) f.1 ∨
        readPos ((cellsOf T).map (·.1)) f.1 < readPos ((cellsOf T).map (·.1)) e.1 := by
      have hc' : e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2 := by
        by_contra hh; push Not at hh; exact hc (Prod.ext hh.1 hh.2)
      rcases Nat.lt_trichotomy e.1.1 f.1.1 with h1 | h1 | h1
      · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inl h1))
      · rcases Nat.lt_or_gt_of_ne (hc'.resolve_left (by omega)) with h2 | h2
        · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inr ⟨h1, h2⟩))
        · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inl h1))
    rw [← hm]
    cases hp : e.2.2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hrp with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    | true =>
      simp only [↓reduceIte]
      rcases hrp with h1 | h1
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
  · exact Or.inr (Or.inl h)

theorem rk_inj_ev (T : STab) (hpos : PosC_ev (cellsOf T)) (e f : (ℕ × ℕ) × ML)
    (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T) (h : rkS_ev (cellsOf T) e = rkS_ev (cellsOf T) f) :
    e = f := by
  by_contra hne
  rcases ltS_total_ev T hpos e f he hf hne with h1 | h1
  · have := rk_lt_ev _ hpos e f he (hpos f hf) h1; omega
  · have := rk_lt_ev _ hpos f e hf (hpos e he) h1; omega

theorem std_perm_ev (T : STab) (hpos : PosC_ev (cellsOf T)) :
    (stdRows T).flatten.Perm (List.range' 1 (cellsOf T).length) := by
  rw [stdRows_flatten_ev]
  have hnd : ((cellsOf T).map fun e => 1 + rkS_ev (cellsOf T) e).Nodup := by
    apply List.Nodup.map_on _ (nodup_cellsOf_ev T)
    intro e he f hf h
    exact rk_inj_ev T hpos e f he hf (by omega)
  apply List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_range' ..)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_range'_1] at hx ⊢
    obtain ⟨e, he, rfl⟩ := hx
    have := rk_lt_len_ev _ e he
    omega
  · rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (List.nodup_range' ..)]
    simp

theorem posC_ev (n : ℕ) (T : STab) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) :
    PosC_ev (cellsOf T) := by
  intro e he
  obtain ⟨i, t, hi, ht, rfl⟩ := (CanonEv.mem_cellsOf_ev T e).mp he
  exact (hr _ (getD_mem T [] i hi) _ (getD_mem _ (0, false) t ht)).1

theorem mem_cells_ev (T : STab) (i t : ℕ) (hi : i < T.length) (ht : t < (T.getD i []).length) :
    ((i, i + t), (T.getD i []).getD t (0, false)) ∈ cellsOf T ∧
      (i, i + t) ∈ (cellsOf T).map (·.1) := by
  have h := (CanonEv.mem_cellsOf_ev T _).mpr ⟨i, t, hi, ht, rfl⟩
  exact ⟨h, List.mem_map.mpr ⟨_, h, rfl⟩⟩

/-- The standardization of a tableau of `MST_P(μ, n)` is a standard shifted tableau. -/
theorem std_isStd_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    IsStdShifted_ev μ.parts (stdRows T) := by
  obtain ⟨hn, hs, hr, hM⟩ := hT
  have hM' : IsMSTP (toFilling n hn μ.parts T) := by simpa [SP.MSTPL, MSTP] using hM
  have hpos := posC_ev n T hr
  have hlenT : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
  have hrl := fun i hi => CanonEv.shape_rowlen_ev T μ.parts hs i hi
  have hent := TypeAEv.toFilling_ent_ev n hn μ T hs hr
  have hrow0 : ∀ i, 0 < (T.getD i []).length → i < T.length := by
    intro i h
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    simp at h
  refine ⟨by rw [stdRows_shape_ev, hs], by rw [← hs, ← cells_len_ev]; exact std_perm_ev T hpos,
    ?_, ?_⟩
  · intro i t ht
    rw [stdRows_len_ev] at ht
    have hi := hrow0 i (by omega)
    have hi' : i < μ.parts.length := by omega
    have h1 : t + 1 < μ.parts.get ⟨i, hi'⟩ := by rw [← hrl i hi']; exact ht
    have h0 : t < μ.parts.get ⟨i, hi'⟩ := by omega
    rw [stdRows_getD_ev T i t (by omega), stdRows_getD_ev T i (t + 1) ht]
    apply Nat.add_lt_add_left
    obtain ⟨m1, -⟩ := mem_cells_ev T i t hi (by omega)
    obtain ⟨-, m2⟩ := mem_cells_ev T i t hi (by omega)
    have e1 := (hent ⟨⟨i, hi'⟩, ⟨t, h0⟩⟩).1
    have e2 := (hent ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩).1
    simp only at e1 e2
    apply rk_lt_ev _ hpos _ _ m1 (by rw [e2]; simp [Filling.absv])
    have c := hM'.row_mono ⟨i, hi'⟩ t h1
    unfold ltS_ev
    rw [e1, e2]
    rcases Nat.lt_or_ge ((toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t, h0⟩⟩)
      ((toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩) with hlt | hge
    · exact Or.inl hlt
    · right
      have heq : (toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t, h0⟩⟩ =
          (toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩ := by omega
      refine ⟨heq, ?_⟩
      have hab := (code_inj_ev _ _ _ _ (by simp [Filling.absv]) (by simp [Filling.absv]) heq).1
      have hp := (lem_diag_a μ _ hM').1 ⟨i, hi'⟩ t h1 hab
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact CanonEv.readPos_lt_ev _ (i, i + (t + 1)) (i, i + t) m2 (Or.inr ⟨rfl, by omega⟩)
  · intro i t ht
    rw [stdRows_len_ev] at ht
    have hi1 := hrow0 (i + 1) (by omega)
    have hi1' : i + 1 < μ.parts.length := by omega
    have hi' : i < μ.parts.length := by omega
    have h2 : t < μ.parts.get ⟨i + 1, hi1'⟩ := by rw [← hrl (i + 1) hi1']; exact ht
    have hlt := SP.getElem_lt (la := μ) (i := i) (j := i + 1) (by omega) hi1'
    have h1 : t + 1 < μ.parts.get ⟨i, hi'⟩ := by
      have : μ.parts.get ⟨i + 1, hi1'⟩ < μ.parts.get ⟨i, hi'⟩ := hlt
      omega
    have ht1 : t + 1 < (T.getD i []).length := by rw [hrl i hi']; exact h1
    rw [stdRows_getD_ev T i (t + 1) ht1, stdRows_getD_ev T (i + 1) t ht]
    apply Nat.add_lt_add_left
    obtain ⟨m1, -⟩ := mem_cells_ev T i (t + 1) (by omega) ht1
    obtain ⟨-, m2⟩ := mem_cells_ev T (i + 1) t hi1 ht
    have e1 := (hent ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩).1
    have e2 := (hent ⟨⟨i + 1, hi1'⟩, ⟨t, h2⟩⟩).1
    simp only at e1 e2
    apply rk_lt_ev _ hpos _ _ m1 (by rw [e2]; simp [Filling.absv])
    have c := hM'.col_mono ⟨i, hi'⟩ ⟨i + 1, hi1'⟩ (t + 1) t h1 h2 rfl (by simp; omega)
    unfold ltS_ev
    rw [e1, e2]
    rcases Nat.lt_or_ge ((toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩)
      ((toFilling n hn μ.parts T).cd ⟨⟨i + 1, hi1'⟩, ⟨t, h2⟩⟩) with hlt' | hge
    · exact Or.inl hlt'
    · right
      have heq : (toFilling n hn μ.parts T).cd ⟨⟨i, hi'⟩, ⟨t + 1, h1⟩⟩ =
          (toFilling n hn μ.parts T).cd ⟨⟨i + 1, hi1'⟩, ⟨t, h2⟩⟩ := by omega
      refine ⟨heq, ?_⟩
      obtain ⟨hab, hpp⟩ := code_inj_ev _ _ _ _ (by simp [Filling.absv]) (by simp [Filling.absv]) heq
      have hp := (lem_diag_a μ _ hM').2 ⟨i, hi'⟩ ⟨i + 1, hi1'⟩ rfl t h1 h2 hab.symm
      rw [hp] at hpp
      simp only [← hpp, ↓reduceIte]
      exact CanonEv.readPos_lt_ev _ (i, i + (t + 1)) (i + 1, i + 1 + t) m2 (Or.inl (by simp))

/-! #### Step 1 of Lemma (lem:evacinv): uniqueness from `(st(T), wt(T))` -/

theorem shape_getD_gen_ev {α : Type*} (X : List (List α)) (a : ℕ) :
    (shapeOf X).getD a 0 = (X.getD a []).length := by
  simp only [shapeOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[a]? <;> simp

theorem map_getD_range_gen_ev {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun j => l.getD j d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

theorem coords_ev (T : STab) :
    (cellsOf T).map (·.1) = (List.range T.length).flatMap fun i =>
      (List.range (T.getD i []).length).map fun t => (i, i + t) := by
  rw [cellsOf_eq_ev, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [rowCells_ev, List.map_map]
  have : ((fun x : (ℕ × ℕ) × ML => x.1) ∘ fun e : ML × ℕ => ((i, i + e.2), e.1)) =
      (fun t => (i, i + t)) ∘ Prod.snd := by funext e; rfl
  rw [this, ← List.map_map, List.zipIdx_map_snd, List.range_eq_range']

theorem coords_eq_ev (T T' : STab) (hsh : shapeOf T = shapeOf T') :
    (cellsOf T).map (·.1) = (cellsOf T').map (·.1) := by
  have hl : T.length = T'.length := by simpa [shapeOf] using congrArg List.length hsh
  have hr : ∀ i, (T.getD i []).length = (T'.getD i []).length := by
    intro i
    have := congrArg (fun l => l.getD i 0) hsh
    simp only [shape_getD_gen_ev] at this
    exact this
  rw [coords_ev, coords_ev, hl]
  apply List.flatMap_congr
  intro i _
  rw [hr]

theorem abs_flat_ev (T : STab) : (cellsOf T).map (·.2.1) = (absRows T).flatten := by
  rw [cellsOf_eq_ev, List.map_flatMap]
  have h1 : ∀ i, (rowCells_ev T i).map (·.2.1) = (T.getD i []).map (·.1) := by
    intro i
    simp only [rowCells_ev, List.map_map]
    have : ((fun x : (ℕ × ℕ) × ML => x.2.1) ∘ fun e : ML × ℕ => ((i, i + e.2), e.1)) =
        (fun x : ML => x.1) ∘ Prod.fst := by funext e; rfl
    rw [this, ← List.map_map, List.zipIdx_map_fst]
  simp only [h1]
  have h2 : (List.range T.length).flatMap (fun i => (T.getD i []).map (·.1)) =
      ((List.range T.length).map fun i => T.getD i []).flatMap (fun row => row.map (·.1)) := by
    rw [List.flatMap_map]
  rw [h2, map_getD_range_gen_ev, absRows, List.flatMap_def]

theorem abs_perm_ev (T T' : STab) (hwt : ∀ k, wtL (absRows T) k = wtL (absRows T') k) :
    ((cellsOf T).map (·.2.1)).Perm ((cellsOf T').map (·.2.1)) := by
  rw [abs_flat_ev, abs_flat_ev, List.perm_iff_count]
  intro k
  have := hwt k
  simpa [wtL, List.count_flatten] using this

theorem code_lt_of_lt_ev (a b : ℕ) (p q : Bool) (h : a < b) : code a p < code b q := by
  cases p <;> cases q <;> simp [code] <;> omega

theorem le_of_code_le_ev (a b : ℕ) (p q : Bool) (_ha : 1 ≤ a) (h : code a p ≤ code b q) : a ≤ b := by
  cases p <;> cases q <;> simp [code] at h <;> omega

theorem filter_abs_ev (C : List ((ℕ × ℕ) × ML)) (p : ℕ → Bool) :
    ((C.map (·.2.1)).filter p).length = (C.filter fun f => p f.2.1).length := by
  rw [List.filter_map, List.length_map]; rfl

/-- Cells with smaller letters come first. -/
theorem rk_ge_ev (C : List ((ℕ × ℕ) × ML)) (e : (ℕ × ℕ) × ML) :
    ((C.map (·.2.1)).filter fun x => decide (x < e.2.1)).length ≤ rkS_ev C e := by
  rw [filter_abs_ev]
  unfold rkS_ev
  apply CanonEv.length_filter_mono_ev
  intro f _ hf
  simp only [decide_eq_true_eq] at hf ⊢
  exact Or.inl (code_lt_of_lt_ev _ _ _ _ hf)

/-- Cells coming before `e` have letters `≤ |e|`, and `e` itself is not among them. -/
theorem rk_lt2_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (e : (ℕ × ℕ) × ML) (he : e ∈ C) :
    rkS_ev C e < ((C.map (·.2.1)).filter fun x => decide (x < e.2.1 + 1)).length := by
  rw [filter_abs_ev]
  unfold rkS_ev
  apply CanonEv.length_filter_lt_ev _ _ _ _ e he
  · simpa using ltS_irrefl_ev _ e
  · simp
  · intro f hf hlt
    simp only [decide_eq_true_eq] at hlt ⊢
    have : mcode f.2 ≤ mcode e.2 := by
      unfold ltS_ev at hlt
      rcases hlt with h | ⟨h, -⟩ <;> omega
    have := le_of_code_le_ev _ _ _ _ (hpos f hf) this
    omega

/-- The cell at row `i`, content `t`, with its entry. -/
def cellAt_ev (T : STab) (i t : ℕ) : (ℕ × ℕ) × ML := ((i, i + t), (T.getD i []).getD t (0, false))

theorem rp_ne_ev (T : STab) (e f : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T)
    (hc : e.1 ≠ f.1) :
    readPos ((cellsOf T).map (·.1)) e.1 < readPos ((cellsOf T).map (·.1)) f.1 ∨
      readPos ((cellsOf T).map (·.1)) f.1 < readPos ((cellsOf T).map (·.1)) e.1 := by
  have hec : e.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨e, he, rfl⟩
  have hfc : f.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨f, hf, rfl⟩
  have hc' : e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2 := by
    by_contra hh; push Not at hh; exact hc (Prod.ext hh.1 hh.2)
  rcases Nat.lt_trichotomy e.1.1 f.1.1 with h1 | h1 | h1
  · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inl h1))
  · rcases Nat.lt_or_gt_of_ne (hc'.resolve_left (by omega)) with h2 | h2
    · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inl h1))

/-- The letter of a cell is determined by its label and the weight. -/
theorem abs_eq_ev (C C' : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hpos' : PosC_ev C')
    (hperm : (C.map (·.2.1)).Perm (C'.map (·.2.1))) (e e' : (ℕ × ℕ) × ML) (he : e ∈ C)
    (he' : e' ∈ C') (hrk : rkS_ev C e = rkS_ev C' e') : e.2.1 = e'.2.1 := by
  have a1 := rk_ge_ev C e
  have a2 := rk_lt2_ev C hpos e he
  have b1 := rk_ge_ev C' e'
  have b2 := rk_lt2_ev C' hpos' e' he'
  have hA : ∀ k, ((C.map (·.2.1)).filter fun x => decide (x < k)).length =
      ((C'.map (·.2.1)).filter fun x => decide (x < k)).length :=
    fun k => (hperm.filter _).length_eq
  have hmono : ∀ k k', k ≤ k' → ((C.map (·.2.1)).filter fun x => decide (x < k)).length ≤
      ((C.map (·.2.1)).filter fun x => decide (x < k')).length := by
    intro k k' hkk
    apply CanonEv.length_filter_mono_ev
    intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  rcases Nat.lt_trichotomy e.2.1 e'.2.1 with h | h | h
  · have := hmono (e.2.1 + 1) e'.2.1 (by omega)
    have := hA e'.2.1
    omega
  · exact h
  · have := hmono (e'.2.1 + 1) e.2.1 (by omega)
    have := hA (e'.2.1 + 1)
    omega

theorem exists_fo_ev (C : List ((ℕ × ℕ) × ML)) (cs : List (ℕ × ℕ)) (k : ℕ)
    (h : ∃ e ∈ C, e.2.1 = k) :
    ∃ u ∈ C, u.2.1 = k ∧ ∀ f ∈ C, f.2.1 = k → readPos cs u.1 ≤ readPos cs f.1 := by
  classical
  obtain ⟨e, he, hk⟩ := h
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (C.toFinset.filter fun f => f.2.1 = k)
    (fun f => readPos cs f.1) ⟨e, by simp [he, hk]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hu hmin
  exact ⟨u, hu.1, hu.2, fun f hf hfk => hmin f ⟨hf, hfk⟩⟩

/-- In a block whose first occurrence `u` is unprimed, a cell is primed iff its label is below
  that of `u`. -/
theorem primed_iff_ev (T : STab) (hpos : PosC_ev (cellsOf T)) (e u : (ℕ × ℕ) × ML)
    (he : e ∈ cellsOf T) (hu : u ∈ cellsOf T) (hk : e.2.1 = u.2.1) (hu2 : u.2.2 = false)
    (hmin : ∀ f ∈ cellsOf T, f.2.1 = u.2.1 →
      readPos ((cellsOf T).map (·.1)) u.1 ≤ readPos ((cellsOf T).map (·.1)) f.1) :
    e.2.2 = true ↔ rkS_ev (cellsOf T) e < rkS_ev (cellsOf T) u := by
  have hp := hpos u hu
  constructor
  · intro hp2
    apply rk_lt_ev _ hpos e u he hp
    left
    simp only [mcode, hk, hp2, hu2, code, ↓reduceIte, Bool.false_eq_true]
    omega
  · intro hlt
    by_contra hne
    have he2 : e.2.2 = false := by simpa using hne
    by_cases heu : e = u
    · rw [heu] at hlt; omega
    · have hc : e.1 ≠ u.1 := fun hh => heu (cells_coord_ev T e u he hu hh)
      have hm := hmin e he hk
      rcases rp_ne_ev T e u he hu hc with h1 | h1
      · omega
      · have := rk_lt_ev _ hpos u e hu (hpos e he) (Or.inr ⟨by
          simp only [mcode, hk, he2, hu2], by simp only [he2, Bool.false_eq_true, ↓reduceIte]; exact h1⟩)
        omega

theorem canon_unique_ev (n : ℕ) (T T' : STab) (hsh : shapeOf T = shapeOf T')
    (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) (hr' : ∀ row ∈ T', ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hc : IsCanonical T) (hc' : IsCanonical T') (hst : stdRows T = stdRows T')
    (hwt : ∀ k, wtL (absRows T) k = wtL (absRows T') k) : T = T' := by
  have hpos := posC_ev n T hr
  have hpos' := posC_ev n T' hr'
  have hcs := coords_eq_ev T T' hsh
  have hperm := abs_perm_ev T T' hwt
  have hl : T.length = T'.length := by simpa [shapeOf] using congrArg List.length hsh
  have hrl : ∀ i, (T.getD i []).length = (T'.getD i []).length := by
    intro i
    have := congrArg (fun l => l.getD i 0) hsh
    simp only [shape_getD_gen_ev] at this
    exact this
  have hmem : ∀ i t, i < T.length → t < (T.getD i []).length →
      cellAt_ev T i t ∈ cellsOf T ∧ cellAt_ev T' i t ∈ cellsOf T' := fun i t hi ht =>
    ⟨(mem_cells_ev T i t hi ht).1, (mem_cells_ev T' i t (by omega) (by rw [← hrl]; exact ht)).1⟩
  have hrk : ∀ i t, i < T.length → t < (T.getD i []).length →
      rkS_ev (cellsOf T) (cellAt_ev T i t) = rkS_ev (cellsOf T') (cellAt_ev T' i t) := by
    intro i t hi ht
    have : ((stdRows T).getD i []).getD t 0 = ((stdRows T').getD i []).getD t 0 := by rw [hst]
    rw [stdRows_getD_ev T i t ht, stdRows_getD_ev T' i t (by rw [← hrl]; exact ht)] at this
    unfold cellAt_ev
    omega
  have habs : ∀ i t, i < T.length → t < (T.getD i []).length →
      (cellAt_ev T i t).2.1 = (cellAt_ev T' i t).2.1 := fun i t hi ht =>
    abs_eq_ev _ _ hpos hpos' hperm _ _ (hmem i t hi ht).1 (hmem i t hi ht).2 (hrk i t hi ht)
  unfold IsCanonical at hc hc'
  dsimp only at hc hc'
  have hmark : ∀ i t, i < T.length → t < (T.getD i []).length →
      (cellAt_ev T i t).2.2 = (cellAt_ev T' i t).2.2 := by
    intro i t hi ht
    obtain ⟨u, huC, huk, humin⟩ := exists_fo_ev (cellsOf T) ((cellsOf T).map (·.1))
      (cellAt_ev T i t).2.1 ⟨_, (hmem i t hi ht).1, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (CanonEv.mem_cellsOf_ev T u).mp huC
    have huC' := (hmem a b ha hb).2
    have huk' : (cellAt_ev T' a b).2.1 = (cellAt_ev T i t).2.1 := by
      rw [← habs a b ha hb]; exact huk
    have humin' : ∀ f' ∈ cellsOf T', f'.2.1 = (cellAt_ev T' a b).2.1 →
        readPos ((cellsOf T').map (·.1)) (cellAt_ev T' a b).1 ≤
          readPos ((cellsOf T').map (·.1)) f'.1 := by
      intro f' hf' hfk
      obtain ⟨c, d, hc1, hd1, rfl⟩ := (CanonEv.mem_cellsOf_ev T' f').mp hf'
      have hc2 : c < T.length := by omega
      have hd2 : d < (T.getD c []).length := by rw [hrl]; exact hd1
      have := humin (cellAt_ev T c d) (hmem c d hc2 hd2).1 (by
        rw [habs c d hc2 hd2]; exact hfk.trans huk')
      rw [← hcs]; exact this
    have hu2 : (cellAt_ev T a b).2.2 = false :=
      hc _ huC (fun f hf hfk => humin f hf (hfk.trans huk))
    have hu2' : (cellAt_ev T' a b).2.2 = false := hc' _ huC' humin'
    have p1 := primed_iff_ev T hpos (cellAt_ev T i t) (cellAt_ev T a b) (hmem i t hi ht).1 huC
      huk.symm hu2 (fun f hf hfk => humin f hf (hfk.trans huk))
    have p2 := primed_iff_ev T' hpos' (cellAt_ev T' i t) (cellAt_ev T' a b) (hmem i t hi ht).2 huC'
      ((habs i t hi ht).symm.trans huk'.symm) hu2' humin'
    rw [hrk i t hi ht, hrk a b ha hb] at p1
    have : (cellAt_ev T i t).2.2 = true ↔ (cellAt_ev T' i t).2.2 = true := p1.trans p2.symm
    cases h1 : (cellAt_ev T i t).2.2 with
    | false =>
      cases h2 : (cellAt_ev T' i t).2.2 with
      | false => rfl
      | true =>
        have h3 := this.mpr h2
        rw [h1] at h3
        exact Bool.noConfusion h3
    | true => exact (this.mp h1).symm
  apply List.ext_getElem hl
  intro i h1 h2
  have hrl' := hrl i
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hrl'
  apply List.ext_getElem hrl'
  intro t ht1 ht2
  have ht : t < (T.getD i []).length := by rw [List.getD_eq_getElem _ _ h1]; exact ht1
  have ea := habs i t h1 ht
  have em := hmark i t h1 ht
  unfold cellAt_ev at ea em
  simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
    List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at ea em
  exact Prod.ext ea em
-- BEGIN-EV:std
/-! #### Ranks for arbitrary lists of cells -/

/-- Cells are determined by their coordinates. -/
def CInj_ev (C : List ((ℕ × ℕ) × ML)) : Prop := ∀ e ∈ C, ∀ f ∈ C, e.1 = f.1 → e = f

theorem rp_ne_gen_ev (C : List ((ℕ × ℕ) × ML)) (e f : (ℕ × ℕ) × ML) (he : e ∈ C) (hf : f ∈ C)
    (hc : e.1 ≠ f.1) :
    readPos (C.map (·.1)) e.1 < readPos (C.map (·.1)) f.1 ∨
      readPos (C.map (·.1)) f.1 < readPos (C.map (·.1)) e.1 := by
  have hec : e.1 ∈ C.map (·.1) := List.mem_map.mpr ⟨e, he, rfl⟩
  have hfc : f.1 ∈ C.map (·.1) := List.mem_map.mpr ⟨f, hf, rfl⟩
  have hc' : e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2 := by
    by_contra hh; push Not at hh; exact hc (Prod.ext hh.1 hh.2)
  rcases Nat.lt_trichotomy e.1.1 f.1.1 with h1 | h1 | h1
  · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inl h1))
  · rcases Nat.lt_or_gt_of_ne (hc'.resolve_left (by omega)) with h2 | h2
    · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (CanonEv.readPos_lt_ev _ e.1 f.1 hfc (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inl (CanonEv.readPos_lt_ev _ f.1 e.1 hec (Or.inl h1))

theorem ltS_total_gen_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (e f : (ℕ × ℕ) × ML) (he : e ∈ C) (hf : f ∈ C) (hne : e ≠ f) :
    ltS_ev (C.map (·.1)) e f ∨ ltS_ev (C.map (·.1)) f e := by
  unfold ltS_ev
  rcases Nat.lt_trichotomy (mcode e.2) (mcode f.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · have hm := (code_inj_ev _ _ _ _ (hpos e he) (hpos f hf) h).2
    have hc : e.1 ≠ f.1 := fun hh => hne (hci e he f hf hh)
    have hrp := rp_ne_gen_ev C e f he hf hc
    rw [← hm]
    cases hp : e.2.2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hrp with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    | true =>
      simp only [↓reduceIte]
      rcases hrp with h1 | h1
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
  · exact Or.inr (Or.inl h)

theorem rk_inj_gen_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (e f : (ℕ × ℕ) × ML) (he : e ∈ C) (hf : f ∈ C) (h : rkS_ev C e = rkS_ev C f) : e = f := by
  by_contra hne
  rcases ltS_total_gen_ev C hpos hci e f he hf hne with h1 | h1
  · have := rk_lt_ev _ hpos e f he (hpos f hf) h1; omega
  · have := rk_lt_ev _ hpos f e hf (hpos e he) h1; omega

/-- The ranks are a permutation of `0, …, |C| - 1`. -/
theorem rk_perm_gen_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (hnd : C.Nodup) : (C.map (rkS_ev C)).Perm (List.range C.length) := by
  have hnd' : (C.map (rkS_ev C)).Nodup :=
    List.Nodup.map_on (fun e he f hf h => rk_inj_gen_ev C hpos hci e f he hf h) hnd
  apply List.perm_of_nodup_nodup_toFinset_eq hnd' List.nodup_range
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨e, he, rfl⟩ := hx
    exact rk_lt_len_ev _ e he
  · rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup List.nodup_range]
    simp

theorem rk_surj_gen_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (hnd : C.Nodup) (l : ℕ) (hl : l < C.length) : ∃ e ∈ C, rkS_ev C e = l := by
  have := (rk_perm_gen_ev C hpos hci hnd).mem_iff.mpr (List.mem_range.mpr hl)
  simpa using this

theorem cInj_cellsOf_ev (T : STab) : CInj_ev (cellsOf T) :=
  fun e he f hf h => cells_coord_ev T e f he hf h
-- END-EV:std


end StdEv

-- BEGIN-EV:defs
namespace EvInvEv

/-! #### The steps of `shiftedEvac`, exposed -/

/-- The reflected tableau `T*`: cells `u* = (m-1-j, m-1-i)` with `k ↦ (n+1-k)'`, `k' ↦ n+1-k`. -/
def starE_ev (n : ℕ) (T : STab) : List ((ℕ × ℕ) × ML) :=
  (cellsOf T).map fun e =>
    (((T.getD 0 []).length - 1 - e.1.2, (T.getD 0 []).length - 1 - e.1.1), (n + 1 - e.2.1, !e.2.2))

/-- The inner cells of the skew shape of `T*`. -/
def innerE_ev (n : ℕ) (T : STab) : List (ℕ × ℕ) :=
  (List.range (T.getD 0 []).length).flatMap fun a =>
    (List.range (T.getD 0 []).length).filterMap fun b =>
      if a ≤ b ∧ ((starE_ev n T).find? fun e => e.1 == (a, b)).isNone then some (a, b) else none

/-- `rect(st(T*))`, as a labelled set of cells. -/
def rectE_ev (n : ℕ) (T : STab) : LTab :=
  rectify ((innerE_ev n T).length + 1) (stdMarked (starE_ev n T)) (innerE_ev n T)

/-- The letter of `T*` with a given label. -/
def letterE_ev (n : ℕ) (T : STab) (l : ℕ) : ℕ :=
  match ((stdMarked (starE_ev n T)).zip (starE_ev n T)).find? (fun p => p.1.2 == l) with
  | some p => p.2.2.1
  | none => 0

/-- The canonical marking of `rect(st(T*))`. -/
def markE_ev (n : ℕ) (T : STab) : List ((ℕ × ℕ) × ML) :=
  (rectE_ev n T).map fun e =>
    (e.1, (letterE_ev n T e.2, decide (e.2 <
      (((rectE_ev n T).filter fun f => letterE_ev n T f.2 == letterE_ev n T e.2).foldl
        (fun acc f => if readPos ((rectE_ev n T).map (·.1)) f.1 <
          readPos ((rectE_ev n T).map (·.1)) acc.1 then f else acc) e).2)))

theorem shiftedEvac_eq_ev (n : ℕ) (T : STab) :
    shiftedEvac n T = rowsOf (markE_ev n T) T.length := rfl


/-- Semistandard marked shifted tableau; the diagonal may be primed. -/
structure IsMSTQ_ev {n ℓ : ℕ} {μ : Fin ℓ → ℕ} (T : Filling n ℓ μ) : Prop where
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

end EvInvEv
-- END-EV:defs

/-! ### CITED BLOCK (standard shifted evacuation; phi-evac session) -/

/-- **Cited** — M. Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50
  (1989), Prop. 8.7 with Cor. 6.3 and Cor. 5.5 (uniqueness of shifted rectification); Step 3 of
  Lemma (lem:evacinv) in the note. For a standard shifted tableau `S` of shape `μ`, bringing `S`
  to anti-normal shape and reflecting back gives the standard shifted evacuation `ev(S)`, again a
  standard shifted tableau of shape `μ`; `ev(S) = rect(S*)`, and `ev(ev(S)) = S`. Here `evStd S`
  is `rect(S*)` computed by `shiftedEvac`. Checked by `#eval` on all 29 standard shifted tableaux
  of the shapes with `|μ| ≤ 5`, `(5,1)`, `(4,2)`, `(4,3)`, `(3,2,1)`. -/
theorem haiman_prop8_7_evStd_cited (μ : SP) (S : OTab) (hS : IsStdShifted_ev μ.parts S) :
    IsStdShifted_ev μ.parts (evStd S) ∧ evStd (evStd S) = S := by
  sorry

-- BEGIN-EV:cited
/-- **Cited** — M. Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*, JCTA 50
  (1989), §1, pp. 198–199 (shifted jeu de taquin on marked tableaux is compatible with
  standardization) and Prop. 8.7 (the shape is preserved); see also B. Sagan, *Shifted tableaux,
  Schur Q-functions, and a conjecture of R. Stanley*, JCTA 45 (1987), §9, and D. Worley, *A theory
  of shifted Young tableaux*, Thesis (1984); Step 4 of Lemma (lem:evacinv) in the note: "shifted
  jeu de taquin preserves the admissibility of standardized marked tableaux". The rectification
  of the standardization of the marked skew tableau `T*` is the standardization of a semistandard
  marked shifted tableau `Z` (primes are allowed on the diagonal) of shape `μ` with the content of
  `T*`, i.e. the reversed weight of `T`. Checked by `#eval` on 432 tableaux `T` (shapes with
  `|μ| ≤ 6`, `n ≤ 3`), with `Z = shiftedEvac n T`. -/
theorem haiman_jdt_admissible_cited (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    ∃ Z : STab, shapeOf Z = μ.parts ∧ (∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) ∧
      (∀ hn : 0 < n, EvInvEv.IsMSTQ_ev (toFilling n hn μ.parts Z)) ∧
      (∀ k, 1 ≤ k → k ≤ n → wtL (absRows Z) k = wtL (absRows T) (n + 1 - k)) ∧
      (EvInvEv.rectE_ev n T).Perm (stdMarked (cellsOf Z)) := by
  sorry
-- END-EV:cited

/-! ### End of CITED BLOCK (standard shifted evacuation) -/

namespace EvInvEv

-- BEGIN-EV:ev
open StdEv

/-! #### The reflected tableau `T*` -/

theorem cell_bound_ev (μ : SP) (T : STab) (hs : shapeOf T = μ.parts) (e : (ℕ × ℕ) × ML)
    (he : e ∈ cellsOf T) : e.1.1 ≤ e.1.2 ∧ e.1.2 < (T.getD 0 []).length := by
  obtain ⟨i, t, hi, ht, rfl⟩ := (CanonEv.mem_cellsOf_ev T e).mp he
  have hl : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
  have r0 := CanonEv.shape_rowlen_ev T μ.parts hs 0 (by omega)
  have ri := CanonEv.shape_rowlen_ev T μ.parts hs i (by omega)
  have hg := strict_gap μ.parts μ.strict (k := 0) (i := i) (by omega) (by omega)
  rw [getD_eq_get' _ _ (by omega : i < μ.parts.length), getD_eq_get' _ _ (by omega)] at hg
  simp only at *
  omega

theorem star_mem_ev (n : ℕ) (T : STab) (x : (ℕ × ℕ) × ML) :
    x ∈ starE_ev n T ↔ ∃ e ∈ cellsOf T, x = (((T.getD 0 []).length - 1 - e.1.2,
      (T.getD 0 []).length - 1 - e.1.1), (n + 1 - e.2.1, !e.2.2)) := by
  simp only [starE_ev, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩

theorem star_inj_ev (_n : ℕ) (μ : SP) (T : STab) (hs : shapeOf T = μ.parts)
    (e f : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T)
    (h : ((T.getD 0 []).length - 1 - e.1.2, (T.getD 0 []).length - 1 - e.1.1) =
      ((T.getD 0 []).length - 1 - f.1.2, (T.getD 0 []).length - 1 - f.1.1)) : e = f := by
  have be := cell_bound_ev μ T hs e he
  have bf := cell_bound_ev μ T hs f hf
  simp only [Prod.mk.injEq] at h
  exact cells_coord_ev T e f he hf (Prod.ext (by omega) (by omega))

theorem star_cinj_ev (n : ℕ) (μ : SP) (T : STab) (hs : shapeOf T = μ.parts) :
    CInj_ev (starE_ev n T) := by
  intro x hx y hy h
  obtain ⟨e, he, rfl⟩ := (star_mem_ev n T x).mp hx
  obtain ⟨f, hf, rfl⟩ := (star_mem_ev n T y).mp hy
  rw [star_inj_ev n μ T hs e f he hf h]

theorem star_nodup_ev (n : ℕ) (μ : SP) (T : STab) (hs : shapeOf T = μ.parts) :
    (starE_ev n T).Nodup := by
  unfold starE_ev
  apply List.Nodup.map_on _ (nodup_cellsOf_ev T)
  intro e he f hf h
  exact star_inj_ev n μ T hs e f he hf (congrArg Prod.fst h)

theorem star_pos_ev (n : ℕ) (T : STab) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) :
    PosC_ev (starE_ev n T) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := (star_mem_ev n T x).mp hx
  obtain ⟨i, t, hi, ht, rfl⟩ := (CanonEv.mem_cellsOf_ev T e).mp he
  have := hr _ (getD_mem T [] i hi) _ (getD_mem _ (0, false) t ht)
  simp only
  omega

theorem star_len_ev (n : ℕ) (T : STab) : (starE_ev n T).length = (shapeOf T).sum := by
  rw [starE_ev, List.length_map, cells_len_ev]

/-- The letters of `T*` and of a tableau of reversed weight form the same multiset. -/
theorem star_abs_perm_ev (n : ℕ) (T Z : STab) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hrZ : ∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k ≤ n → wtL (absRows Z) k = wtL (absRows T) (n + 1 - k)) :
    ((starE_ev n T).map (·.2.1)).Perm ((cellsOf Z).map (·.2.1)) := by
  have hstar : (starE_ev n T).map (·.2.1) = ((absRows T).flatten).map (fun x => n + 1 - x) := by
    rw [← abs_flat_ev, starE_ev, List.map_map, List.map_map]; rfl
  have hmemT : ∀ x ∈ (absRows T).flatten, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    obtain ⟨row, hrow, hxr⟩ := List.mem_flatten.mp hx
    simp only [absRows, List.mem_map] at hrow
    obtain ⟨row', hrow', rfl⟩ := hrow
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxr
    exact hr row' hrow' e he
  have hmemZ : ∀ x ∈ (absRows Z).flatten, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    obtain ⟨row, hrow, hxr⟩ := List.mem_flatten.mp hx
    simp only [absRows, List.mem_map] at hrow
    obtain ⟨row', hrow', rfl⟩ := hrow
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxr
    exact hrZ row' hrow' e he
  have hwt : ∀ (X : STab) k, wtL (absRows X) k = (absRows X).flatten.count k := by
    intro X k; simp [wtL, List.count_flatten]
  rw [hstar, abs_flat_ev, List.perm_iff_count]
  intro k
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [← hwt Z, hw k hk.1 hk.2, hwt T, List.count_eq_length_filter, List.count_eq_length_filter,
      List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    have := hmemT x hx
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor <;> intro h <;> omega
  · rw [List.count_eq_zero.mpr, List.count_eq_zero.mpr]
    · intro hmem; exact hk (hmemZ k hmem)
    · intro hmem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      have := hmemT x hx
      exact hk ⟨by omega, by omega⟩

theorem find_zip_map_ev {α β : Type*} (g : α → β) (p : β → Bool) : ∀ (l : List α),
    ((l.map g).zip l).find? (fun q => p q.1) = (l.find? (fun a => p (g a))).map (fun a => (g a, a))
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases p (g a)
    · simpa using find_zip_map_ev g p l
    · rfl

theorem letterE_eq_ev (n : ℕ) (T : STab) (l : ℕ) :
    letterE_ev n T l = match (starE_ev n T).find?
        (fun e => 1 + rkS_ev (starE_ev n T) e == l) with
      | some e => e.2.1
      | none => 0 := by
  unfold letterE_ev
  rw [stdMarked_eq_ev]
  have := find_zip_map_ev (fun e : (ℕ × ℕ) × ML => (e.1, 1 + rkS_ev (starE_ev n T) e))
    (fun q => q.2 == l) (starE_ev n T)
  rw [this]
  cases (starE_ev n T).find? (fun e => 1 + rkS_ev (starE_ev n T) e == l) <;> rfl

/-- The letter attached to the label of a cell of `Z` is the letter of that cell. -/
theorem letterE_cell_ev (n : ℕ) (μ : SP) (T Z : STab) (hs : shapeOf T = μ.parts)
    (hsZ : shapeOf Z = μ.parts) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hrZ : ∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k ≤ n → wtL (absRows Z) k = wtL (absRows T) (n + 1 - k))
    (c : (ℕ × ℕ) × ML) (hc : c ∈ cellsOf Z) :
    letterE_ev n T (1 + rkS_ev (cellsOf Z) c) = c.2.1 := by
  have hposS := star_pos_ev n T hr
  have hposZ := posC_ev n Z hrZ
  have hlen : (starE_ev n T).length = (cellsOf Z).length := by
    rw [star_len_ev, cells_len_ev, hs, hsZ]
  obtain ⟨e0, he0, hrk0⟩ := rk_surj_gen_ev _ hposS (star_cinj_ev n μ T hs) (star_nodup_ev n μ T hs)
    (rkS_ev (cellsOf Z) c) (by rw [hlen]; exact rk_lt_len_ev _ c hc)
  rw [letterE_eq_ev]
  cases hf : (starE_ev n T).find?
      (fun e => 1 + rkS_ev (starE_ev n T) e == 1 + rkS_ev (cellsOf Z) c) with
  | none =>
    have := List.find?_eq_none.mp hf e0 he0
    simp [hrk0] at this
  | some e' =>
    have h1 := List.find?_some hf
    simp only [beq_iff_eq] at h1
    exact abs_eq_ev _ _ hposS hposZ (star_abs_perm_ev n T Z hr hrZ hw) e' c
      (List.mem_of_find?_eq_some hf) hc (by omega)
-- END-EV:ev

-- BEGIN-EV:ev2
/-! #### `E(T)` is the canonical form of the tableau `Z` of the citation -/

theorem foldl_min_ev {α : Type*} (key : α → ℕ) : ∀ (B : List α) (e : α),
    (B.foldl (fun acc f => if key f < key acc then f else acc) e = e ∨
      B.foldl (fun acc f => if key f < key acc then f else acc) e ∈ B) ∧
    key (B.foldl (fun acc f => if key f < key acc then f else acc) e) ≤ key e ∧
    ∀ f ∈ B, key (B.foldl (fun acc f => if key f < key acc then f else acc) e) ≤ key f := by
  intro B
  induction B with
  | nil => intro e; simp
  | cons b B ih =>
    intro e
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (if key b < key e then b else e)
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; split_ifs
        · right; simp
        · left; rfl
      · right; exact List.mem_cons_of_mem _ h1
    · refine le_trans h2 ?_; split_ifs <;> omega
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · refine le_trans h2 ?_; split_ifs <;> omega
      · exact h3 f hf

theorem readPos_perm_ev (cs cs' : List (ℕ × ℕ)) (h : cs.Perm cs') (c : ℕ × ℕ) :
    readPos cs c = readPos cs' c := by
  unfold readPos; exact (h.filter _).length_eq

theorem rowsOf_perm_ev {β : Type*} (L L' : List ((ℕ × ℕ) × β)) (h : L.Perm L')
    (hci : ∀ e ∈ L, ∀ f ∈ L, e.1 = f.1 → e = f) (N : ℕ) : rowsOf L N = rowsOf L' N := by
  unfold rowsOf
  apply List.map_congr_left
  intro i _
  congr 1
  have hp : ((L.filter fun e => decide (e.1.1 = i)).mergeSort fun a b => decide (a.1.2 ≤ b.1.2)).Perm
      ((L'.filter fun e => decide (e.1.1 = i)).mergeSort fun a b => decide (a.1.2 ≤ b.1.2)) :=
    (List.mergeSort_perm _ _).trans ((h.filter _).trans (List.mergeSort_perm _ _).symm)
  have hs : ∀ M : List ((ℕ × ℕ) × β),
      (M.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)).Pairwise
        (fun a b => decide (a.1.2 ≤ b.1.2) = true) := by
    intro M
    apply List.pairwise_mergeSort
    · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  apply List.Perm.eq_of_pairwise _ (hs _) (hs _) hp
  intro a b ha hb h1 h2
  have ha' := (List.mergeSort_perm _ _).mem_iff.mp ha
  have hb' := (List.mergeSort_perm _ _).mem_iff.mp hb
  simp only [List.mem_filter, decide_eq_true_eq] at ha' hb' h1 h2
  exact hci a ha'.1 b (h.mem_iff.mpr hb'.1) (Prod.ext (by omega) (by omega))

/-- First occurrence of its letter (in reading order), for a list of cells. -/
def isFO_ev (C : List ((ℕ × ℕ) × ML)) (c : (ℕ × ℕ) × ML) : Prop :=
  ∀ f ∈ C, f.2.1 = c.2.1 → readPos (C.map (·.1)) c.1 ≤ readPos (C.map (·.1)) f.1

instance (C : List ((ℕ × ℕ) × ML)) (c : (ℕ × ℕ) × ML) : Decidable (isFO_ev C c) := by
  unfold isFO_ev; infer_instance

/-- In a block with first occurrence `u`: the label of `c` is below that of `u` iff `c` is primed
  and `c ≠ u`. -/
theorem lt_first_iff_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (c u : (ℕ × ℕ) × ML) (hc : c ∈ C) (hu : u ∈ C) (hk : u.2.1 = c.2.1) (hmin : isFO_ev C u) :
    rkS_ev C c < rkS_ev C u ↔ c.2.2 = true ∧ c ≠ u := by
  have hrp : c ≠ u → readPos (C.map (·.1)) u.1 < readPos (C.map (·.1)) c.1 := by
    intro hne
    have h1 := hmin c hc hk.symm
    rcases rp_ne_gen_ev C c u hc hu (fun hh => hne (hci c hc u hu hh)) with h2 | h2
    · omega
    · exact h2
  constructor
  · intro hlt
    have hne : c ≠ u := by rintro rfl; omega
    refine ⟨?_, hne⟩
    by_contra hcp
    have hc2 : c.2.2 = false := by simpa using hcp
    have : ltS_ev (C.map (·.1)) u c := by
      unfold ltS_ev
      cases hu2 : u.2.2 with
      | true =>
        left
        simp only [mcode, hk, hu2, hc2, code, ↓reduceIte, Bool.false_eq_true]
        have := hpos c hc; omega
      | false =>
        right
        refine ⟨by simp only [mcode, hk, hu2, hc2], ?_⟩
        simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        exact hrp hne
    have := rk_lt_ev C hpos u c hu (hpos c hc) this
    omega
  · rintro ⟨hc2, hne⟩
    apply rk_lt_ev C hpos c u hc (hpos u hu)
    unfold ltS_ev
    cases hu2 : u.2.2 with
    | false =>
      left
      simp only [mcode, hk, hu2, hc2, code, ↓reduceIte, Bool.false_eq_true]
      have := hpos c hc; omega
    | true =>
      right
      refine ⟨by simp only [mcode, hk, hu2, hc2], ?_⟩
      simp only [↓reduceIte]
      exact hrp hne

theorem isFO_unique_ev (C : List ((ℕ × ℕ) × ML)) (hci : CInj_ev C) (c u : (ℕ × ℕ) × ML)
    (hc : c ∈ C) (hu : u ∈ C) (hk : u.2.1 = c.2.1) (hmin : isFO_ev C u) :
    isFO_ev C c ↔ c = u := by
  constructor
  · intro h
    by_contra hne
    have h1 := hmin c hc hk.symm
    have h2 := h u hu hk
    rcases rp_ne_gen_ev C c u hc hu (fun hh => hne (hci c hc u hu hh)) with h3 | h3 <;> omega
  · rintro rfl; exact hmin

/-- The canonical form of a list tableau: unprime the first occurrence of every letter. -/
def canL_ev (Z : STab) : STab :=
  (List.range Z.length).map fun i => (rowCells_ev Z i).map fun c =>
    (c.2.1, c.2.2 && !decide (isFO_ev (cellsOf Z) c))

/-- The marking function of `markE_ev`. -/
def markFn_ev (n : ℕ) (T : STab) (e : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ML :=
  (e.1, (letterE_ev n T e.2, decide (e.2 <
    (((rectE_ev n T).filter fun f => letterE_ev n T f.2 == letterE_ev n T e.2).foldl
      (fun acc f => if readPos ((rectE_ev n T).map (·.1)) f.1 <
        readPos ((rectE_ev n T).map (·.1)) acc.1 then f else acc) e).2)))

theorem markE_eq_ev (n : ℕ) (T : STab) : markE_ev n T = (rectE_ev n T).map (markFn_ev n T) := rfl

/-- The mark computed by `shiftedEvac` at the cell `c` of `Z`. -/
theorem markFn_cell_ev (n : ℕ) (μ : SP) (T Z : STab) (hs : shapeOf T = μ.parts)
    (hsZ : shapeOf Z = μ.parts) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hrZ : ∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k ≤ n → wtL (absRows Z) k = wtL (absRows T) (n + 1 - k))
    (hperm : (rectE_ev n T).Perm (stdMarked (cellsOf Z))) (c : (ℕ × ℕ) × ML)
    (hc : c ∈ cellsOf Z) :
    markFn_ev n T (c.1, 1 + rkS_ev (cellsOf Z) c) =
      (c.1, (c.2.1, c.2.2 && !decide (isFO_ev (cellsOf Z) c))) := by
  have hposZ := posC_ev n Z hrZ
  have hciZ := cInj_cellsOf_ev Z
  rw [stdMarked_eq_ev] at hperm
  have hcs : ((rectE_ev n T).map (·.1)).Perm ((cellsOf Z).map (·.1)) := by
    have := hperm.map (·.1)
    rwa [List.map_map] at this
  have hlet := letterE_cell_ev n μ T Z hs hsZ hr hrZ hw
  have hmemR : ∀ d ∈ cellsOf Z, (d.1, 1 + rkS_ev (cellsOf Z) d) ∈ rectE_ev n T :=
    fun d hd => hperm.mem_iff.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
  obtain ⟨h1, -, h3⟩ := foldl_min_ev (fun x : (ℕ × ℕ) × ℕ => readPos ((rectE_ev n T).map (·.1)) x.1)
    ((rectE_ev n T).filter fun f => letterE_ev n T f.2 ==
      letterE_ev n T (1 + rkS_ev (cellsOf Z) c)) (c.1, 1 + rkS_ev (cellsOf Z) c)
  -- the first cell of the block
  have hfR : ((rectE_ev n T).filter fun f => letterE_ev n T f.2 ==
      letterE_ev n T (1 + rkS_ev (cellsOf Z) c)).foldl
      (fun acc f => if readPos ((rectE_ev n T).map (·.1)) f.1 <
        readPos ((rectE_ev n T).map (·.1)) acc.1 then f else acc)
      (c.1, 1 + rkS_ev (cellsOf Z) c) ∈ rectE_ev n T := by
    rcases h1 with h | h
    · rw [h]; exact hmemR c hc
    · exact (List.mem_filter.mp h).1
  obtain ⟨u, hu, hfu⟩ := List.mem_map.mp (hperm.mem_iff.mp hfR)
  have hku : u.2.1 = c.2.1 := by
    rcases h1 with h | h
    · rw [h] at hfu
      have : u.1 = c.1 := (Prod.mk.injEq _ _ _ _ ▸ hfu : u.1 = c.1 ∧ _).1
      rw [hciZ u hu c hc this]
    · have := (List.mem_filter.mp h).2
      rw [← hfu] at this
      simp only [beq_iff_eq] at this
      rw [hlet u hu, hlet c hc] at this
      exact this
  have hmin : isFO_ev (cellsOf Z) u := by
    intro f hf hfk
    have hb : (f.1, 1 + rkS_ev (cellsOf Z) f) ∈ (rectE_ev n T).filter fun f =>
        letterE_ev n T f.2 == letterE_ev n T (1 + rkS_ev (cellsOf Z) c) := by
      refine List.mem_filter.mpr ⟨hmemR f hf, ?_⟩
      simp only [beq_iff_eq]
      rw [hlet f hf, hlet c hc, hfk, hku]
    have := h3 _ hb
    rw [← hfu] at this
    simp only at this
    rw [readPos_perm_ev _ _ hcs, readPos_perm_ev _ _ hcs] at this
    exact this
  unfold markFn_ev
  simp only
  rw [← hfu]
  refine Prod.ext rfl (Prod.ext (hlet c hc) ?_)
  simp only
  have i1 := lt_first_iff_ev (cellsOf Z) hposZ hciZ c u hc hu hku hmin
  have i2 := isFO_unique_ev (cellsOf Z) hciZ c u hc hu hku hmin
  by_cases hcu : c = u
  · have hfo : isFO_ev (cellsOf Z) c := i2.mpr hcu
    have hn : ¬ (1 + rkS_ev (cellsOf Z) c < 1 + rkS_ev (cellsOf Z) u) := by rw [hcu]; omega
    simp [hn, hfo]
  · have hfo : ¬ isFO_ev (cellsOf Z) c := fun h => hcu (i2.mp h)
    cases hp : c.2.2 with
    | false =>
      have hn : ¬ (1 + rkS_ev (cellsOf Z) c < 1 + rkS_ev (cellsOf Z) u) := by
        intro h; have := (i1.mp (by omega)).1; rw [hp] at this; exact Bool.noConfusion this
      simp [hn]
    | true =>
      have hy : 1 + rkS_ev (cellsOf Z) c < 1 + rkS_ev (cellsOf Z) u := by
        have := i1.mpr ⟨hp, hcu⟩; omega
      simp [hy, hfo]

/-- **Lemma (lem:evacinv), Step 4**, the note's reconstruction: `E(T)` is the canonical form of
  the tableau `Z` whose standardization is `rect(st(T*))`. -/
theorem evac_eq_canL_ev (n : ℕ) (μ : SP) (T Z : STab) (hs : shapeOf T = μ.parts)
    (hsZ : shapeOf Z = μ.parts) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hrZ : ∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k ≤ n → wtL (absRows Z) k = wtL (absRows T) (n + 1 - k))
    (hperm : (rectE_ev n T).Perm (stdMarked (cellsOf Z))) : shiftedEvac n T = canL_ev Z := by
  have hlen : T.length = Z.length := by
    have h1 : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
    have h2 : Z.length = μ.parts.length := by rw [← hsZ]; simp [shapeOf]
    omega
  have hp : (markE_ev n T).Perm ((cellsOf Z).map fun c =>
      (c.1, (c.2.1, c.2.2 && !decide (isFO_ev (cellsOf Z) c)))) := by
    rw [markE_eq_ev]
    have h1 := hperm.map (markFn_ev n T)
    rw [stdMarked_eq_ev, List.map_map] at h1
    refine h1.trans (List.Perm.of_eq ?_)
    apply List.map_congr_left
    intro c hc
    exact markFn_cell_ev n μ T Z hs hsZ hr hrZ hw hperm c hc
  rw [shiftedEvac_eq_ev, hlen]
  rw [← rowsOf_perm_ev _ _ hp.symm (by
    intro e he f hf h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
    rw [cInj_cellsOf_ev Z c hc d hd h]) Z.length]
  exact rowsOf_map_ev Z _

/-! #### The canonical form of a semistandard marked tableau lies in `MST_P` -/

variable {n : ℕ} {μ : SP}

/-- Going down a column, the marked value weakly increases. -/
theorem colQ_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (hQ : IsMSTQ_ev F)
    (i t : ℕ) (hi : i < μ.parts.length) (ht : t < μ.parts.get ⟨i, hi⟩) :
    ∀ d a b (ha : a < μ.parts.length) (hb : b < μ.parts.get ⟨a, ha⟩), a + d = i → a + b = i + t →
      F.cd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ≤ F.cd ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := by
  intro d
  induction d with
  | zero =>
    intro a b ha hb h1 h2
    have e1 : a = i := by omega
    subst e1
    have e2 : b = t := by omega
    subst e2
    exact le_refl _
  | succ d ih =>
    intro a b ha hb h1 h2
    have ha1 : a + 1 < μ.parts.length := by omega
    have hgap := strict_gap μ.parts μ.strict (k := a + 1) (i := i) (by omega) hi
    rw [getD_eq_get' _ i hi, getD_eq_get' _ (a + 1) ha1] at hgap
    have hb1 : b - 1 < μ.parts.get ⟨a + 1, ha1⟩ := by omega
    have hc := hQ.col_mono ⟨a, ha⟩ ⟨a + 1, ha1⟩ b (b - 1) hb hb1 rfl (by simp; omega)
    have h4 := ih (a + 1) (b - 1) ha1 hb1 (by omega) (by omega)
    exact le_trans hc h4

/-- Unprime the diagonal. -/
def unDiag_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) :
    Filling n μ.parts.length (fun i => μ.parts.get i) :=
  fun u => if u.2.val = 0 then ((F u).1, false) else F u

open Classical in
/-- Unprime the first occurrence of every letter. -/
noncomputable def canQ_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) :
    Filling n μ.parts.length (fun i => μ.parts.get i) :=
  fun u => ((F u).1, (F u).2 && !decide (CanonEv.FO_ev F u))

theorem unDiag_fst_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : (unDiag_ev F u).1 = (F u).1 := by
  unfold unDiag_ev; split_ifs <;> rfl

theorem unDiag_cd_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    F.cd u ≤ (unDiag_ev F).cd u ∧ (u.2.val ≠ 0 → (unDiag_ev F).cd u = F.cd u) ∧
      (u.2.val = 0 → (unDiag_ev F).cd u = 2 * F.absv u) := by
  by_cases h : u.2.val = 0
  · refine ⟨?_, fun hh => absurd h hh, fun _ => ?_⟩
    · unfold Filling.cd Filling.absv Filling.pr unDiag_ev
      simp only [h, ↓reduceIte, code, Bool.false_eq_true]
      cases (F u).2 <;> simp
    · unfold Filling.cd Filling.absv Filling.pr unDiag_ev
      simp only [h, ↓reduceIte, code, Bool.false_eq_true]
  · refine ⟨?_, fun _ => ?_, fun hh => absurd hh h⟩
    · unfold Filling.cd Filling.absv Filling.pr unDiag_ev
      simp only [h, ↓reduceIte]; exact le_refl _
    · unfold Filling.cd Filling.absv Filling.pr unDiag_ev
      simp only [h, ↓reduceIte]

theorem unDiag_mstp_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hQ : IsMSTQ_ev F) : IsMSTP (unDiag_ev F) := by
  have habs : ∀ u, (unDiag_ev F).absv u = F.absv u := fun u => by
    simp [Filling.absv, unDiag_fst_ev]
  have hpr : ∀ u, (unDiag_ev F).pr u = true → F.pr u = true ∧ u.2.val ≠ 0 := by
    intro u h
    by_cases h0 : u.2.val = 0
    · unfold Filling.pr unDiag_ev at h
      simp only [h0, ↓reduceIte] at h
      exact absurd h (by simp)
    · unfold Filling.pr unDiag_ev at h
      simp only [h0, ↓reduceIte] at h
      exact ⟨h, h0⟩
  have hpr0 : ∀ u, u.2.val ≠ 0 → (unDiag_ev F).pr u = F.pr u := by
    intro u h0
    unfold Filling.pr unDiag_ev; simp only [h0, ↓reduceIte]
  constructor
  · intro i t h
    have ht0 : t < μ.parts.get i := by omega
    have c := hQ.row_mono i t h
    have h1 := unDiag_cd_ev F ⟨i, ⟨t + 1, h⟩⟩
    rw [h1.2.1 (by show t + 1 ≠ 0; omega)]
    by_cases ht : t = 0
    · subst ht
      have h00 : 0 < μ.parts.get i := ht0
      have h0 := unDiag_cd_ev F ⟨i, ⟨0, h00⟩⟩
      rw [h0.2.2 rfl]
      by_contra hlt
      push Not at hlt
      -- then both cells are `k'`
      have hk : 1 ≤ F.absv ⟨i, ⟨0, h00⟩⟩ := by simp [Filling.absv]
      have hk1 : 1 ≤ F.absv ⟨i, ⟨0 + 1, h⟩⟩ := by simp [Filling.absv]
      have hlow : 2 * F.absv ⟨i, ⟨0, h00⟩⟩ - 1 ≤ F.cd ⟨i, ⟨0, h00⟩⟩ := by
        unfold Filling.cd code; split_ifs <;> omega
      have e1 : F.cd ⟨i, ⟨0 + 1, h⟩⟩ = code (F.absv ⟨i, ⟨0, h00⟩⟩) true := by
        simp only [code, ↓reduceIte]; omega
      have e0 : F.cd ⟨i, ⟨0, h00⟩⟩ = code (F.absv ⟨i, ⟨0, h00⟩⟩) true := by
        simp only [code, ↓reduceIte]; omega
      have i1 := code_inj_ev _ _ _ _ hk1 hk e1
      have i0 := code_inj_ev _ _ _ _ hk hk e0
      exact hQ.primed_row i 0 (0 + 1) (by omega) h (by omega) i0.2 i1.2 i1.1.symm
    · have h0 := unDiag_cd_ev F ⟨i, ⟨t, ht0⟩⟩
      rw [h0.2.1 (by show t ≠ 0; exact ht)]
      exact c
  · intro i i' t t' ht ht' e1 e2
    have c := hQ.col_mono i i' t t' ht ht' e1 e2
    have h1 := unDiag_cd_ev F ⟨i, ⟨t, ht⟩⟩
    have h2 := unDiag_cd_ev F ⟨i', ⟨t', ht'⟩⟩
    rw [h1.2.1 (by show t ≠ 0; omega)]
    exact le_trans c h2.1
  · intro i t t' ht ht' htt hp hp' ha
    rw [habs, habs] at ha
    exact hQ.primed_row i t t' ht ht' htt (hpr _ hp).1 (hpr _ hp').1 ha
  · intro i i' t t' ht ht' hii e2 hp hp' ha
    rw [habs, habs] at ha
    rw [Fin.lt_def] at hii
    have hp1 : F.pr ⟨i, ⟨t, ht⟩⟩ = false := by rw [← hpr0 _ (by show t ≠ 0; omega)]; exact hp
    by_cases hF' : F.pr ⟨i', ⟨t', ht'⟩⟩ = false
    · exact hQ.unprimed_col i i' t t' ht ht' (by rw [Fin.lt_def]; exact hii) e2 hp1 hF' ha
    · have hF'' : F.pr ⟨i', ⟨t', ht'⟩⟩ = true := by simpa using hF'
      have c := colQ_ev F hQ i'.val t' i'.isLt ht' (i'.val - i.val) i.val t i.isLt ht (by omega) e2
      have hk : 1 ≤ F.absv ⟨i, ⟨t, ht⟩⟩ := by simp [Filling.absv]
      simp only [Fin.eta] at c
      unfold Filling.cd at c
      rw [hp1, hF'', ← ha] at c
      simp only [code, Bool.false_eq_true, ↓reduceIte] at c
      omega
  · intro i h
    unfold Filling.pr unDiag_ev; simp

theorem canQ_fst_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : (canQ_ev F u).1 = (F u).1 := rfl

theorem canQ_mstp_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (hQ : IsMSTQ_ev F) : IsMSTP (canQ_ev F) ∧ CanonEv.CanF_ev (canQ_ev F) := by
  classical
  have hM := unDiag_mstp_ev F hQ
  have hfo : ∀ u, CanonEv.FO_ev (unDiag_ev F) u ↔ CanonEv.FO_ev F u :=
    fun u => CanonEv.FO_congr_ev F (unDiag_ev F) (unDiag_fst_ev F) u
  have hfo' : ∀ u, CanonEv.FO_ev (canQ_ev F) u ↔ CanonEv.FO_ev F u :=
    fun u => CanonEv.FO_congr_ev F (canQ_ev F) (canQ_fst_ev F) u
  refine ⟨CanonEv.markchange_ev (unDiag_ev F) (canQ_ev F) hM
    (fun u => by rw [canQ_fst_ev, unDiag_fst_ev]) ?_ ?_, ?_⟩
  · intro u hu
    have hu' : ¬ CanonEv.FO_ev F u := fun h => hu ((hfo u).mpr h)
    have h0 : u.2.val ≠ 0 := fun h0 => hu (CanonEv.diag_fo_ev _ hM u h0)
    unfold canQ_ev unDiag_ev
    simp [hu', h0]
  · intro i h
    have := (hfo _).mp (CanonEv.diag_fo_ev _ hM ⟨i, ⟨0, h⟩⟩ rfl)
    unfold Filling.pr canQ_ev
    simp [this]
  · intro u hu
    have := (hfo' u).mp hu
    unfold Filling.pr canQ_ev
    simp [this]

theorem rowCells_abs_ev (Z : STab) (i : ℕ) :
    (rowCells_ev Z i).map (·.2.1) = (Z.getD i []).map (·.1) := by
  simp only [rowCells_ev, List.map_map]
  have : ((fun x : (ℕ × ℕ) × ML => x.2.1) ∘ fun e : ML × ℕ => ((i, i + e.2), e.1)) =
      (fun x : ML => x.1) ∘ Prod.fst := by funext e; rfl
  rw [this, ← List.map_map, List.zipIdx_map_fst]

theorem canL_row_ev (Z : STab) (i : ℕ) :
    (canL_ev Z).getD i [] = (rowCells_ev Z i).map fun c =>
      (c.2.1, c.2.2 && !decide (isFO_ev (cellsOf Z) c)) := by
  unfold canL_ev
  by_cases hi : i < Z.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have : rowCells_ev Z i = [] := by
      simp [rowCells_ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : Z.length ≤ i)]
    simp [List.getD_eq_getElem?_getD, hi, this]

theorem absRows_canL_ev (Z : STab) : absRows (canL_ev Z) = absRows Z := by
  apply List.ext_getElem (by simp [absRows, canL_ev])
  intro i h1 h2
  have hi : i < Z.length := by simpa [absRows] using h2
  have e1 := TypeAEv.absRows_getD_row_ev (canL_ev Z) i
  have e2 := TypeAEv.absRows_getD_row_ev Z i
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2, canL_row_ev, List.map_map]
  exact rowCells_abs_ev Z i

theorem rep_canL_ev (hn : 0 < n) (Z : STab) (hsZ : shapeOf Z = μ.parts)
    (hrZ : ∀ row ∈ Z, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) :
    CanonEv.Rep_ev (canL_ev Z) (canQ_ev (toFilling n hn μ.parts Z)) := by
  classical
  have hR := CanonEv.rep_of_mstp_ev hn Z hsZ hrZ
  constructor
  · rw [← hsZ]
    apply List.ext_getElem (by simp [shapeOf, canL_ev])
    intro i h1 h2
    have hi : i < Z.length := by simpa [shapeOf] using h2
    have := congrArg List.length (canL_row_ev Z i)
    rw [List.length_map, rowCells_len_ev] at this
    simp only [shapeOf, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa [canL_ev] using hi), List.getD_eq_getElem _ _ hi] at this
    exact this
  · intro u
    have hlen := hR.rowlen_ev u.1.val u.1.isLt
    have ht : u.2.val < (Z.getD u.1.val []).length := by rw [hlen]; exact u.2.isLt
    rw [canL_row_ev, List.getD_eq_getElem _ _ (by simpa [rowCells_len_ev] using ht),
      List.getElem_map, rowCells_get_ev Z _ _ ht, hR.ent u]
    simp only
    refine Prod.ext rfl ?_
    simp only [Filling.pr, canQ_ev]
    congr 2
    exact decide_eq_decide.mpr (hR.fo_ev u)
-- END-EV:ev2

-- BEGIN-EV:ev3
/-! #### `st(E(T)) = rect(st(T*))` -/

/-- The cell map of the canonical form. -/
def canFn_ev (C : List ((ℕ × ℕ) × ML)) (c : (ℕ × ℕ) × ML) : (ℕ × ℕ) × ML :=
  (c.1, (c.2.1, c.2.2 && !decide (isFO_ev C c)))

theorem rowCells_canL_ev (Z : STab) (i : ℕ) :
    rowCells_ev (canL_ev Z) i = (rowCells_ev Z i).map (canFn_ev (cellsOf Z)) := by
  have hl : ((canL_ev Z).getD i []).length = (Z.getD i []).length := by
    rw [canL_row_ev, List.length_map, rowCells_len_ev]
  apply List.ext_getElem (by rw [rowCells_len_ev, hl, List.length_map, rowCells_len_ev])
  intro t h1 h2
  have ht : t < (Z.getD i []).length := by
    rw [rowCells_len_ev, hl] at h1; exact h1
  rw [rowCells_get_ev _ i t (by rw [hl]; exact ht), List.getElem_map, rowCells_get_ev Z i t ht,
    canL_row_ev, List.getD_eq_getElem _ _ (by simpa [rowCells_len_ev] using ht), List.getElem_map,
    rowCells_get_ev Z i t ht]
  rfl

theorem cellsOf_canL_ev (Z : STab) :
    cellsOf (canL_ev Z) = (cellsOf Z).map (canFn_ev (cellsOf Z)) := by
  have hl : (canL_ev Z).length = Z.length := by simp [canL_ev]
  rw [cellsOf_eq_ev, cellsOf_eq_ev, hl, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact rowCells_canL_ev Z i

/-- The standardization order within one letter. -/
theorem ltS_same_ev (cs : List (ℕ × ℕ)) (f c : (ℕ × ℕ) × ML) (hk : f.2.1 = c.2.1)
    (hpos : 1 ≤ c.2.1) :
    ltS_ev cs f c ↔ (f.2.2 = true ∧ c.2.2 = false) ∨
      (f.2.2 = c.2.2 ∧ (if c.2.2 then readPos cs f.1 > readPos cs c.1
        else readPos cs f.1 < readPos cs c.1)) := by
  unfold ltS_ev mcode code
  rw [hk]
  cases f.2.2 <;> cases c.2.2 <;> simp <;> omega

/-- The standardization order between different letters. -/
theorem ltS_diff_ev (cs : List (ℕ × ℕ)) (f c : (ℕ × ℕ) × ML) (hk : f.2.1 ≠ c.2.1)
    (hf : 1 ≤ f.2.1) (hc : 1 ≤ c.2.1) : ltS_ev cs f c ↔ f.2.1 < c.2.1 := by
  unfold ltS_ev mcode code
  cases f.2.2 <;> cases c.2.2 <;> simp <;> omega

/-- Passing to the canonical form does not change the standardization order. -/
theorem can_ltS_ev (C : List ((ℕ × ℕ) × ML)) (hpos : PosC_ev C) (hci : CInj_ev C)
    (f c : (ℕ × ℕ) × ML) (hf : f ∈ C) (hc : c ∈ C) :
    ltS_ev (C.map (·.1)) (canFn_ev C f) (canFn_ev C c) ↔ ltS_ev (C.map (·.1)) f c := by
  by_cases hk : f.2.1 = c.2.1
  · rw [ltS_same_ev _ (canFn_ev C f) (canFn_ev C c) hk (hpos c hc), ltS_same_ev _ f c hk (hpos c hc)]
    have hrp1 : isFO_ev C c → f ≠ c →
        readPos (C.map (·.1)) c.1 < readPos (C.map (·.1)) f.1 := by
      intro h hne
      have h1 := h f hf hk
      rcases rp_ne_gen_ev C f c hf hc (fun hh => hne (hci f hf c hc hh)) with h2 | h2 <;> omega
    have hrp2 : isFO_ev C f → f ≠ c →
        readPos (C.map (·.1)) f.1 < readPos (C.map (·.1)) c.1 := by
      intro h hne
      have h1 := h c hc hk.symm
      rcases rp_ne_gen_ev C f c hf hc (fun hh => hne (hci f hf c hc hh)) with h2 | h2 <;> omega
    simp only [canFn_ev]
    by_cases hFf : isFO_ev C f
    · by_cases hFc : isFO_ev C c
      · have hfc : f = c := ((isFO_unique_ev C hci f c hf hc hk.symm hFc).mp hFf)
        subst hfc
        simp only [hFf, decide_true, Bool.not_true, Bool.and_false]
        cases f.2.2 <;> simp
      · have hne : f ≠ c := fun h => hFc (h ▸ hFf)
        have := hrp2 hFf hne
        simp only [hFf, hFc, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.and_false, Bool.and_true]
        cases f.2.2 <;> cases c.2.2 <;> simp <;> omega
    · by_cases hFc : isFO_ev C c
      · have hne : f ≠ c := fun h => hFf (h ▸ hFc)
        have := hrp1 hFc hne
        simp only [hFf, hFc, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.and_false, Bool.and_true]
        cases f.2.2 <;> cases c.2.2 <;> simp <;> omega
      · simp only [hFf, hFc, decide_false, Bool.not_false, Bool.and_true]
  · rw [ltS_diff_ev _ (canFn_ev C f) (canFn_ev C c) hk (hpos f hf) (hpos c hc),
      ltS_diff_ev _ f c hk (hpos f hf) (hpos c hc)]
    rfl

theorem rk_canL_ev (Z : STab) (hpos : PosC_ev (cellsOf Z)) (c : (ℕ × ℕ) × ML)
    (hc : c ∈ cellsOf Z) :
    rkS_ev (cellsOf (canL_ev Z)) (canFn_ev (cellsOf Z) c) = rkS_ev (cellsOf Z) c := by
  rw [cellsOf_canL_ev]
  unfold rkS_ev
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro f hf
  have hcs : ((cellsOf Z).map (canFn_ev (cellsOf Z))).map (·.1) = (cellsOf Z).map (·.1) := by
    rw [List.map_map]; rfl
  simp only [Function.comp_apply, hcs]
  exact decide_eq_decide.mpr (can_ltS_ev _ hpos (cInj_cellsOf_ev Z) f c hf hc)

theorem stdRows_canL_ev (Z : STab) (hpos : PosC_ev (cellsOf Z)) :
    stdRows (canL_ev Z) = stdRows Z := by
  have hl : (canL_ev Z).length = Z.length := by simp [canL_ev]
  rw [stdRows_eq_ev, stdRows_eq_ev, hl]
  apply List.map_congr_left
  intro i hi
  rw [rowCells_canL_ev, List.map_map]
  apply List.map_congr_left
  intro c hc
  have hcZ : c ∈ cellsOf Z := by
    rw [cellsOf_eq_ev]; exact List.mem_flatMap.mpr ⟨i, hi, hc⟩
  simp only [Function.comp_apply]
  rw [rk_canL_ev Z hpos c hcZ]

/-- `st(E(T))` is `rect(st(T*))`, read row by row. -/
theorem stdRows_evac_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    stdRows (shiftedEvac n T) = rowsOf (rectE_ev n T) T.length := by
  obtain ⟨Z, hsZ, hrZ, -, hw, hperm⟩ := haiman_jdt_admissible_cited n μ T hT
  obtain ⟨-, hs, hr, -⟩ := hT
  have hlen : T.length = Z.length := by
    have h1 : T.length = μ.parts.length := by rw [← hs]; simp [shapeOf]
    have h2 : Z.length = μ.parts.length := by rw [← hsZ]; simp [shapeOf]
    omega
  rw [evac_eq_canL_ev n μ T Z hs hsZ hr hrZ hw hperm, stdRows_canL_ev Z (posC_ev n Z hrZ), hlen]
  unfold stdRows
  apply rowsOf_perm_ev _ _ hperm.symm
  rw [stdMarked_eq_ev]
  intro e he f hf h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
  rw [cInj_cellsOf_ev Z c hc d hd h]
-- END-EV:ev3

-- BEGIN-EV:ev4
/-! #### Step 2 of Lemma (lem:evacinv): reflection commutes with standardization -/

variable {n : ℕ} {μ : SP}

theorem mstq_of_mstp_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (h : IsMSTP F) :
    IsMSTQ_ev F := ⟨h.row_mono, h.col_mono, h.primed_row, h.unprimed_col⟩

/-- Along a row, the marked value weakly increases. -/
theorem rowQ_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (hQ : IsMSTQ_ev F)
    (i : Fin μ.parts.length) : ∀ d t (ht : t < μ.parts.get i) (ht' : t + d < μ.parts.get i),
      F.cd ⟨i, ⟨t, ht⟩⟩ ≤ F.cd ⟨i, ⟨t + d, ht'⟩⟩ := by
  intro d
  induction d with
  | zero => intro t ht ht'; exact le_refl _
  | succ d ih =>
    intro t ht ht'
    exact le_trans (ih t ht (by omega)) (hQ.row_mono i (t + d) ht')

theorem readPos_lt_conv_ev (cs : List (ℕ × ℕ)) (c c' : ℕ × ℕ) (_hc : c ∈ cs) (hc' : c' ∈ cs)
    (h : readPos cs c < readPos cs c') : c'.1 < c.1 ∨ (c.1 = c'.1 ∧ c.2 < c'.2) := by
  by_contra hh
  rcases Nat.lt_trichotomy c.1 c'.1 with h1 | h1 | h1
  · have := CanonEv.readPos_lt_ev cs c c' hc' (Or.inl h1); omega
  · rcases Nat.lt_trichotomy c.2 c'.2 with h2 | h2 | h2
    · exact hh (Or.inr ⟨h1, h2⟩)
    · have : c = c' := Prod.ext h1 h2
      rw [this] at h; omega
    · have := CanonEv.readPos_lt_ev cs c c' hc' (Or.inr ⟨h1.symm, h2⟩); omega
  · exact hh (Or.inl h1)

theorem cd_inj_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i))
    (v w : Cell μ.parts.length (fun i => μ.parts.get i)) (h : F.cd v = F.cd w) :
    F.absv v = F.absv w ∧ F.pr v = F.pr w :=
  code_inj_ev _ _ _ _ (by simp [Filling.absv]) (by simp [Filling.absv]) h

/-- Equal unprimed letters: the one read first lies in a column further left. -/
theorem geo_unprimed_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (hM : IsMSTP F)
    (i i' : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i')
    (hcd : F.cd ⟨i, ⟨t, ht⟩⟩ = F.cd ⟨i', ⟨t', ht'⟩⟩) (hp : F.pr ⟨i, ⟨t, ht⟩⟩ = false)
    (hord : i'.val < i.val ∨ (i.val = i'.val ∧ i.val + t < i'.val + t')) :
    i.val + t < i'.val + t' := by
  rcases hord with hlt | h
  · by_contra hge
    obtain ⟨hab, hpp⟩ := cd_inj_ev F _ _ hcd
    rw [hp] at hpp
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · exact hM.unprimed_col i' i t' t ht' ht (by rw [Fin.lt_def]; exact hlt) heq hpp.symm hp hab.symm
    · have hg := strict_gap μ.parts μ.strict (k := i'.val) (i := i.val) (by omega) i.isLt
      rw [getD_eq_get' _ _ i.isLt, getD_eq_get' _ _ i'.isLt] at hg
      have hx : i.val + t - i'.val < μ.parts.get i' := by
        have : t < μ.parts.get i := ht
        simp only [Fin.eta] at hg; omega
      have r := rowQ_ev F (mstq_of_mstp_ev F hM) i' (i.val + t - i'.val - t') t' ht' (by
        rw [show t' + (i.val + t - i'.val - t') = i.val + t - i'.val by omega]; exact hx)
      simp only [show t' + (i.val + t - i'.val - t') = i.val + t - i'.val by omega] at r
      have c := colQ_ev F (mstq_of_mstp_ev F hM) i.val t i.isLt ht (i.val - i'.val) i'.val
        (i.val + t - i'.val) i'.isLt hx (by omega) (by omega)
      simp only [Fin.eta] at c
      have hxcd : F.cd ⟨i', ⟨i.val + t - i'.val, hx⟩⟩ = F.cd ⟨i, ⟨t, ht⟩⟩ := by omega
      obtain ⟨hab2, hpp2⟩ := cd_inj_ev F _ _ hxcd
      rw [hp] at hpp2
      exact hM.unprimed_col i' i (i.val + t - i'.val) t hx ht (by rw [Fin.lt_def]; exact hlt)
        (by omega) hpp2 hp hab2
  · exact h.2

/-- Equal primed letters: the one read first lies in a lower row and weakly to the left. -/
theorem geo_primed_ev (F : Filling n μ.parts.length (fun i => μ.parts.get i)) (hM : IsMSTP F)
    (i i' : Fin μ.parts.length) (t t' : ℕ) (ht : t < μ.parts.get i) (ht' : t' < μ.parts.get i')
    (hcd : F.cd ⟨i, ⟨t, ht⟩⟩ = F.cd ⟨i', ⟨t', ht'⟩⟩) (hp : F.pr ⟨i, ⟨t, ht⟩⟩ = true)
    (hord : i.val < i'.val ∨ (i'.val = i.val ∧ i'.val + t' < i.val + t)) :
    i.val < i'.val ∧ i'.val + t' ≤ i.val + t := by
  obtain ⟨hab, hpp⟩ := cd_inj_ev F _ _ hcd
  rw [hp] at hpp
  have hrow : i.val < i'.val := by
    rcases hord with h | h
    · exact h
    · exfalso
      have hii : i' = i := Fin.ext h.1
      subst hii
      exact hM.primed_row i' t' t ht' ht (by omega) hpp.symm hp hab.symm
  refine ⟨hrow, ?_⟩
  by_contra hgt
  have hg := strict_gap μ.parts μ.strict (k := i.val) (i := i'.val) (by omega) i'.isLt
  rw [getD_eq_get' _ _ i'.isLt, getD_eq_get' _ _ i.isLt] at hg
  have hx : i'.val + t' - i.val < μ.parts.get i := by
    have : t' < μ.parts.get i' := ht'
    simp only [Fin.eta] at hg; omega
  have r := rowQ_ev F (mstq_of_mstp_ev F hM) i (i'.val + t' - i.val - t) t ht (by
    rw [show t + (i'.val + t' - i.val - t) = i'.val + t' - i.val by omega]; exact hx)
  simp only [show t + (i'.val + t' - i.val - t) = i'.val + t' - i.val by omega] at r
  have c := colQ_ev F (mstq_of_mstp_ev F hM) i'.val t' i'.isLt ht' (i'.val - i.val) i.val
    (i'.val + t' - i.val) i.isLt hx (by omega) (by omega)
  simp only [Fin.eta] at c
  have hxcd : F.cd ⟨i, ⟨i'.val + t' - i.val, hx⟩⟩ = F.cd ⟨i, ⟨t, ht⟩⟩ := by omega
  obtain ⟨hab2, hpp2⟩ := cd_inj_ev F _ _ hxcd
  rw [hp] at hpp2
  exact hM.primed_row i t (i'.val + t' - i.val) ht hx (by omega) hp hpp2 hab2.symm

/-- Reflection of a cell in the anti-diagonal of `δ_m`. -/
def reflC_ev (m : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (m - 1 - c.2, m - 1 - c.1)

/-- The cell map `T ↦ T*`. -/
def starFn_ev (n m : ℕ) (e : (ℕ × ℕ) × ML) : (ℕ × ℕ) × ML :=
  (reflC_ev m e.1, (n + 1 - e.2.1, !e.2.2))

theorem starE_map_ev (n : ℕ) (T : STab) :
    starE_ev n T = (cellsOf T).map (starFn_ev n (T.getD 0 []).length) := rfl

theorem star_coords_ev (n : ℕ) (T : STab) :
    (starE_ev n T).map (·.1) = (cellsOf T).map fun e => reflC_ev (T.getD 0 []).length e.1 := by
  rw [starE_map_ev, List.map_map]; rfl

/-- **Step 2** (one direction): if `u` is before `v` in the standardization order of `T`, then
  `v*` is before `u*` in that of `T*`. -/
theorem step2_fwd_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T)
    (e f : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T)
    (h : ltS_ev ((cellsOf T).map (·.1)) e f) :
    ltS_ev ((starE_ev n T).map (·.1)) (starFn_ev n (T.getD 0 []).length f)
      (starFn_ev n (T.getD 0 []).length e) := by
  obtain ⟨hn, hs, hr, hM⟩ := hT
  have hM' : IsMSTP (toFilling n hn μ.parts T) := by simpa [SP.MSTPL, MSTP] using hM
  have hR := CanonEv.rep_of_mstp_ev hn T hs hr
  have be := cell_bound_ev μ T hs e he
  have bf := cell_bound_ev μ T hs f hf
  have hes : reflC_ev (T.getD 0 []).length e.1 ∈ (starE_ev n T).map (·.1) := by
    rw [star_coords_ev]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hfs : reflC_ev (T.getD 0 []).length f.1 ∈ (starE_ev n T).map (·.1) := by
    rw [star_coords_ev]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have hec : e.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨e, he, rfl⟩
  have hfc : f.1 ∈ (cellsOf T).map (·.1) := List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨v, rfl⟩ := (hR.mem_ev e).mp he
  obtain ⟨w, rfl⟩ := (hR.mem_ev f).mp hf
  obtain ⟨i, ⟨t, ht⟩⟩ := v
  obtain ⟨i', ⟨t', ht'⟩⟩ := w
  have hav : (toFilling n hn μ.parts T).absv ⟨i, ⟨t, ht⟩⟩ ≤ n := by
    have := ((toFilling n hn μ.parts T) ⟨i, ⟨t, ht⟩⟩).1.isLt; simp only [Filling.absv]; omega
  have haw : (toFilling n hn μ.parts T).absv ⟨i', ⟨t', ht'⟩⟩ ≤ n := by
    have := ((toFilling n hn μ.parts T) ⟨i', ⟨t', ht'⟩⟩).1.isLt; simp only [Filling.absv]; omega
  have hav1 : 1 ≤ (toFilling n hn μ.parts T).absv ⟨i, ⟨t, ht⟩⟩ := by simp [Filling.absv]
  have haw1 : 1 ≤ (toFilling n hn μ.parts T).absv ⟨i', ⟨t', ht'⟩⟩ := by simp [Filling.absv]
  simp only at be bf hes hfs hec hfc
  unfold ltS_ev at h ⊢
  simp only [starFn_ev, mcode] at h ⊢
  rcases h with hlt | ⟨heq, hord⟩
  · left
    rcases Nat.lt_trichotomy ((toFilling n hn μ.parts T).absv ⟨i, ⟨t, ht⟩⟩)
      ((toFilling n hn μ.parts T).absv ⟨i', ⟨t', ht'⟩⟩) with h1 | h1 | h1
    · exact code_lt_of_lt_ev _ _ _ _ (by omega)
    · rw [h1] at hlt ⊢
      revert hlt
      cases (toFilling n hn μ.parts T).pr ⟨i, ⟨t, ht⟩⟩ <;>
        cases (toFilling n hn μ.parts T).pr ⟨i', ⟨t', ht'⟩⟩ <;> simp [code] <;> omega
    · have := le_of_code_le_ev _ _ _ _ hav1 hlt.le
      omega
  · obtain ⟨hab, hpp⟩ := code_inj_ev _ _ _ _ hav1 haw1 heq
    right
    refine ⟨by rw [hab, hpp], ?_⟩
    have hcd : (toFilling n hn μ.parts T).cd ⟨i, ⟨t, ht⟩⟩ =
        (toFilling n hn μ.parts T).cd ⟨i', ⟨t', ht'⟩⟩ := heq
    cases hpw : (toFilling n hn μ.parts T).pr ⟨i', ⟨t', ht'⟩⟩ with
    | false =>
      rw [hpw] at hord hpp
      simp only [Bool.false_eq_true, ↓reduceIte] at hord
      simp only [hpp, Bool.not_false, ↓reduceIte]
      have ho := readPos_lt_conv_ev _ _ _ hec hfc hord
      simp only at ho
      have hg := geo_unprimed_ev _ hM' i i' t t' ht ht' hcd hpp ho
      exact CanonEv.readPos_lt_ev _ _ _ hes (Or.inl (by simp only [reflC_ev]; omega))
    | true =>
      rw [hpw] at hord hpp
      simp only [↓reduceIte] at hord
      simp only [hpp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ho := readPos_lt_conv_ev _ _ _ hfc hec hord
      simp only at ho
      obtain ⟨g1, g2⟩ := geo_primed_ev _ hM' i i' t t' ht ht' hcd hpp ho
      apply CanonEv.readPos_lt_ev _ _ _ hfs
      simp only [reflC_ev]
      omega

/-- The cell map `st(T) ↦ (st T)*` on the cells of `T` (with `M = |μ|`): the letter is
  `M + 1 - st(T)(u) = M - rank(u)`, primed. -/
def uFn_ev (M m : ℕ) (C : List ((ℕ × ℕ) × ML)) (e : (ℕ × ℕ) × ML) : (ℕ × ℕ) × ML :=
  (reflC_ev m e.1, (M - rkS_ev C e, true))

theorem unprimed_row_ev (S : OTab) (i : ℕ) :
    (unprimedSTab S).getD i [] = (S.getD i []).map fun x => (x, false) := by
  simp only [unprimedSTab, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S[i]? <;> simp

theorem cellsOf_unprimed_ev (T : STab) :
    cellsOf (unprimedSTab (stdRows T)) =
      (cellsOf T).map fun e => (e.1, (1 + rkS_ev (cellsOf T) e, false)) := by
  have hl : (unprimedSTab (stdRows T)).length = T.length := by
    simp [unprimedSTab, stdRows_eq_ev]
  have key : ∀ g : (ℕ × ℕ) × ML → (ℕ × ℕ) × ML, (cellsOf T).map g =
      (List.range T.length).flatMap (fun i => (rowCells_ev T i).map g) := by
    intro g; rw [cellsOf_eq_ev, List.map_flatMap]
  rw [key, cellsOf_eq_ev (unprimedSTab (stdRows T)), hl]
  apply List.flatMap_congr
  intro i _
  have hrl : ((unprimedSTab (stdRows T)).getD i []).length = (T.getD i []).length := by
    rw [unprimed_row_ev, List.length_map, stdRows_len_ev]
  apply List.ext_getElem (by rw [rowCells_len_ev, hrl, List.length_map, rowCells_len_ev])
  intro t h1 h2
  have ht : t < (T.getD i []).length := by rw [rowCells_len_ev, hrl] at h1; exact h1
  rw [rowCells_get_ev _ i t (by rw [hrl]; exact ht), List.getElem_map, rowCells_get_ev T i t ht,
    unprimed_row_ev,
    List.getD_eq_getElem _ _ (by rw [List.length_map, stdRows_len_ev]; exact ht),
    List.getElem_map, ← List.getD_eq_getElem _ 0 (by rw [stdRows_len_ev]; exact ht),
    stdRows_getD_ev T i t ht]

theorem stdM_ev (T : STab) : ((stdRows T).map List.length).sum = (cellsOf T).length := by
  rw [cells_len_ev, ← stdRows_shape_ev]; rfl

theorem starE_unprimed_ev (T : STab) :
    starE_ev ((stdRows T).map List.length).sum (unprimedSTab (stdRows T)) =
      (cellsOf T).map (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T)) := by
  have hm : ((unprimedSTab (stdRows T)).getD 0 []).length = (T.getD 0 []).length := by
    rw [unprimed_row_ev, List.length_map, stdRows_len_ev]
  rw [starE_map_ev, cellsOf_unprimed_ev, List.map_map, hm, stdM_ev]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, starFn_ev, uFn_ev, Bool.not_false]
  congr 2
  omega

theorem uFn_coords_ev (M m : ℕ) (C : List ((ℕ × ℕ) × ML)) :
    (C.map (uFn_ev M m C)).map (·.1) = C.map fun e => reflC_ev m e.1 := by
  rw [List.map_map]; rfl

/-- **Lemma (lem:evacinv), Step 2**: `u` is before `v` in `st(T)` iff `v*` is before `u*` in
  `st(T*)`; in terms of `(st T)*`, whose letters are `M - rank`. -/
theorem step2_iff_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T)
    (e f : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) (hf : f ∈ cellsOf T) :
    ltS_ev ((starE_ev n T).map (·.1))
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) f)
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) e) ↔
      ltS_ev ((starE_ev n T).map (·.1)) (starFn_ev n (T.getD 0 []).length f)
        (starFn_ev n (T.getD 0 []).length e) := by
  have hr := hT.2.2.1
  have hpos := posC_ev n T hr
  have hci := cInj_cellsOf_ev T
  have hposS : ∀ x ∈ cellsOf T, 1 ≤ (starFn_ev n (T.getD 0 []).length x).2.1 := by
    intro x hx
    obtain ⟨i, t, hi, ht, rfl⟩ := (CanonEv.mem_cellsOf_ev T x).mp hx
    have := hr _ (getD_mem T [] i hi) _ (getD_mem _ (0, false) t ht)
    simp only [starFn_ev]; omega
  by_cases hfe : f = e
  · subst hfe
    exact ⟨fun h => absurd h (ltS_irrefl_ev _ _), fun h => absurd h (ltS_irrefl_ev _ _)⟩
  · have hre := rk_lt_len_ev _ e he
    have hrf := rk_lt_len_ev _ f hf
    have hne : rkS_ev (cellsOf T) f ≠ rkS_ev (cellsOf T) e :=
      fun h => hfe (rk_inj_gen_ev _ hpos hci f e hf he h)
    have h1 : ltS_ev ((starE_ev n T).map (·.1))
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) f)
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) e) ↔
        rkS_ev (cellsOf T) e < rkS_ev (cellsOf T) f := by
      rw [ltS_diff_ev _ _ _ (by simp only [uFn_ev]; omega) (by simp only [uFn_ev]; omega)
        (by simp only [uFn_ev]; omega)]
      simp only [uFn_ev]; omega
    have h2 : rkS_ev (cellsOf T) e < rkS_ev (cellsOf T) f ↔
        ltS_ev ((cellsOf T).map (·.1)) e f := by
      constructor
      · intro hlt
        by_contra hn
        rcases ltS_total_gen_ev _ hpos hci e f he hf (fun h => hfe h.symm) with h | h
        · exact hn h
        · have := rk_lt_ev _ hpos f e hf (hpos e he) h; omega
      · exact fun h => rk_lt_ev _ hpos e f he (hpos f hf) h
    rw [h1, h2]
    constructor
    · exact step2_fwd_ev n μ T hT e f he hf
    · intro hs
      by_contra hn
      rcases ltS_total_gen_ev _ hpos hci e f he hf (fun h => hfe h.symm) with h | h
      · exact hn h
      · have h3 := step2_fwd_ev n μ T hT f e hf he h
        exact ltS_irrefl_ev _ _ (ltS_trans_ev _ _ _ _ (hposS f hf) (hposS e he) (hposS f hf) hs h3)

/-- **Step 2**: `st((st T)*) = st(T*)`, as labelled lists of cells. -/
theorem stdMarked_star_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    stdMarked (starE_ev ((stdRows T).map List.length).sum (unprimedSTab (stdRows T))) =
      stdMarked (starE_ev n T) := by
  rw [starE_unprimed_ev, starE_map_ev, stdMarked_eq_ev, stdMarked_eq_ev, List.map_map, List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  refine Prod.ext rfl ?_
  simp only
  congr 1
  unfold rkS_ev
  rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro f hf
  have hc1 := uFn_coords_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T)
  have hc2 : ((cellsOf T).map (starFn_ev n (T.getD 0 []).length)).map (·.1) =
      (starE_ev n T).map (·.1) := by rw [starE_map_ev]
  have hc3 := star_coords_ev n T
  simp only [Function.comp_apply, hc1, hc2]
  rw [← hc3]
  exact decide_eq_decide.mpr (step2_iff_ev n μ T hT e f he hf)
-- END-EV:ev4

-- BEGIN-EV:ev5
/-! #### `ev(st(T))` is `rect(st(T*))`, read row by row -/

theorem find_coord_ev (L : List ((ℕ × ℕ) × ML)) (c : ℕ × ℕ) :
    (L.find? fun e => e.1 == c).isNone = ((L.map (·.1)).find? fun x => x == c).isNone := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.find?_cons]
    cases h : a.1 == c with
    | false => exact ih
    | true => rfl

theorem innerE_congr_ev (n n' : ℕ) (T T' : STab)
    (hm : (T.getD 0 []).length = (T'.getD 0 []).length)
    (hc : (starE_ev n T).map (·.1) = (starE_ev n' T').map (·.1)) :
    innerE_ev n T = innerE_ev n' T' := by
  unfold innerE_ev
  simp only [find_coord_ev, hm, hc]

/-- **Step 2**, consequence: `T` and `st(T)` have the same rectification `rect(st(T*))`. -/
theorem rectE_unprimed_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    rectE_ev ((stdRows T).map List.length).sum (unprimedSTab (stdRows T)) = rectE_ev n T := by
  have hm : ((unprimedSTab (stdRows T)).getD 0 []).length = (T.getD 0 []).length := by
    rw [unprimed_row_ev, List.length_map, stdRows_len_ev]
  have hc : (starE_ev ((stdRows T).map List.length).sum (unprimedSTab (stdRows T))).map (·.1) =
      (starE_ev n T).map (·.1) := by
    rw [starE_unprimed_ev, uFn_coords_ev, star_coords_ev]
  unfold rectE_ev
  rw [innerE_congr_ev _ n _ T hm hc, stdMarked_star_ev n μ T hT]

theorem count_gt_ev (r : ℕ) : ∀ M,
    ((List.range M).filter fun x => decide (r < x)).length = M - (r + 1) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : r < M
    · simp [h]; omega
    · simp [h]; omega

/-- In `(st T)*` the label of a cell is its letter. -/
theorem star_label_ev (n : ℕ) (T : STab) (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n)
    (e : (ℕ × ℕ) × ML) (he : e ∈ cellsOf T) :
    1 + rkS_ev ((cellsOf T).map (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T)))
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) e) =
      (cellsOf T).length - rkS_ev (cellsOf T) e := by
  have hpos := posC_ev n T hr
  have hci := cInj_cellsOf_ev T
  have hre := rk_lt_len_ev _ e he
  have hL : rkS_ev ((cellsOf T).map (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T)))
      (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) e) =
      ((cellsOf T).filter fun f => decide (rkS_ev (cellsOf T) e < rkS_ev (cellsOf T) f)).length := by
    unfold rkS_ev
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro f hf
    simp only [Function.comp_apply]
    apply decide_eq_decide.mpr
    have hrf : (List.filter (fun f_1 => decide (ltS_ev (List.map (fun x => x.1) (cellsOf T)) f_1 f))
        (cellsOf T)).length < (cellsOf T).length := rk_lt_len_ev _ f hf
    have hre' : (List.filter (fun f_1 => decide (ltS_ev (List.map (fun x => x.1) (cellsOf T)) f_1 e))
        (cellsOf T)).length < (cellsOf T).length := rk_lt_len_ev _ e he
    by_cases hfe : f = e
    · subst hfe
      exact ⟨fun h => absurd h (ltS_irrefl_ev _ _), fun h => absurd h (by omega)⟩
    · have hne : (List.filter (fun f_1 => decide (ltS_ev (List.map (fun x => x.1) (cellsOf T)) f_1 f))
          (cellsOf T)).length ≠
          (List.filter (fun f_1 => decide (ltS_ev (List.map (fun x => x.1) (cellsOf T)) f_1 e))
          (cellsOf T)).length :=
        fun h => hfe (rk_inj_gen_ev _ hpos hci f e hf he h)
      rw [ltS_diff_ev _ _ _ (by simp only [uFn_ev, rkS_ev]; omega)
        (by simp only [uFn_ev, rkS_ev]; omega) (by simp only [uFn_ev, rkS_ev]; omega)]
      simp only [uFn_ev, rkS_ev]; omega
  have h1 : ((cellsOf T).filter fun f => decide (rkS_ev (cellsOf T) e < rkS_ev (cellsOf T) f)).length =
      (((cellsOf T).map (rkS_ev (cellsOf T))).filter fun x =>
        decide (rkS_ev (cellsOf T) e < x)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hL, h1, ((rk_perm_gen_ev _ hpos hci (nodup_cellsOf_ev T)).filter _).length_eq, count_gt_ev]
  omega

/-- In `(st T)*`, the letter with label `l` is `l`. -/
theorem letterE_std_ev (n : ℕ) (μ : SP) (T : STab) (hs : shapeOf T = μ.parts)
    (hr : ∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ n) (l : ℕ) (hl1 : 1 ≤ l)
    (hl : l ≤ (cellsOf T).length) :
    letterE_ev ((stdRows T).map List.length).sum (unprimedSTab (stdRows T)) l = l := by
  rw [letterE_eq_ev, starE_unprimed_ev]
  have hposU : PosC_ev ((cellsOf T).map
      (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T))) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := rk_lt_len_ev _ e he
    simp only [uFn_ev]; omega
  have hinj : ∀ e ∈ cellsOf T, ∀ f ∈ cellsOf T,
      (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) e).1 =
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T) f).1 → e = f :=
    fun e he f hf h => star_inj_ev n μ T hs e f he hf h
  have hciU : CInj_ev ((cellsOf T).map
      (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T))) := by
    intro x hx y hy h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    rw [hinj e he f hf h]
  have hndU : ((cellsOf T).map
      (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T))).Nodup :=
    List.Nodup.map_on (fun e he f hf h => hinj e he f hf (congrArg Prod.fst h)) (nodup_cellsOf_ev T)
  obtain ⟨x0, hx0, hrk0⟩ := rk_surj_gen_ev _ hposU hciU hndU (l - 1) (by
    rw [List.length_map]; omega)
  cases hf : ((cellsOf T).map (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T))).find?
      (fun e => 1 + rkS_ev ((cellsOf T).map
        (uFn_ev (cellsOf T).length (T.getD 0 []).length (cellsOf T))) e == l) with
  | none =>
    have := List.find?_eq_none.mp hf x0 hx0
    simp only [beq_iff_eq] at this
    omega
  | some x =>
    have h1 := List.find?_some hf
    simp only [beq_iff_eq] at h1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have := star_label_ev n T hr e he
    simp only
    show (cellsOf T).length - rkS_ev (cellsOf T) e = l
    omega

/-- Relabelling the entries of a labelled set of cells by their labels. -/
theorem absRows_rowsOf_ev (R : LTab) (G : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ML)
    (hG : ∀ e ∈ R, (G e).1 = e.1 ∧ (G e).2.1 = e.2)
    (hci : ∀ e ∈ R, ∀ f ∈ R, e.1 = f.1 → e = f) (N : ℕ) :
    absRows (rowsOf (R.map G) N) = rowsOf R N := by
  unfold rowsOf absRows
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  have hmemS : ∀ x ∈ (R.filter fun e => decide (e.1.1 = i)).mergeSort
      (fun a b => decide (a.1.2 ≤ b.1.2)), x ∈ R ∧ x.1.1 = i := by
    intro x hx
    have := (List.mergeSort_perm _ _).mem_iff.mp hx
    simpa using this
  have key : ((R.map G).filter fun e => decide (e.1.1 = i)).mergeSort
      (fun a b => decide (a.1.2 ≤ b.1.2)) =
      ((R.filter fun e => decide (e.1.1 = i)).mergeSort
        (fun a b => decide (a.1.2 ≤ b.1.2))).map G := by
    have hs1 : (((R.map G).filter fun e => decide (e.1.1 = i)).mergeSort
        (fun a b => decide (a.1.2 ≤ b.1.2))).Pairwise
        (fun a b => decide (a.1.2 ≤ b.1.2) = true) := by
      apply List.pairwise_mergeSort
      · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
      · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hs2 : (((R.filter fun e => decide (e.1.1 = i)).mergeSort
        (fun a b => decide (a.1.2 ≤ b.1.2))).map G).Pairwise
        (fun a b => decide (a.1.2 ≤ b.1.2) = true) := by
      rw [List.pairwise_map]
      have : ((R.filter fun e => decide (e.1.1 = i)).mergeSort
          (fun a b => decide (a.1.2 ≤ b.1.2))).Pairwise
          (fun a b => decide (a.1.2 ≤ b.1.2) = true) := by
        apply List.pairwise_mergeSort
        · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
        · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      apply this.imp_of_mem
      intro a b ha hb hab
      rw [(hG a (hmemS a ha).1).1, (hG b (hmemS b hb).1).1]
      exact hab
    have hp : (((R.map G).filter fun e => decide (e.1.1 = i)).mergeSort
        (fun a b => decide (a.1.2 ≤ b.1.2))).Perm
        (((R.filter fun e => decide (e.1.1 = i)).mergeSort
          (fun a b => decide (a.1.2 ≤ b.1.2))).map G) := by
      refine (List.mergeSort_perm _ _).trans ?_
      rw [List.filter_map]
      have : R.filter ((fun e : (ℕ × ℕ) × ML => decide (e.1.1 = i)) ∘ G) =
          R.filter fun e => decide (e.1.1 = i) := by
        apply List.filter_congr
        intro e he
        simp only [Function.comp_apply, (hG e he).1]
      rw [this]
      exact ((List.mergeSort_perm _ _).symm).map G
    apply List.Perm.eq_of_pairwise _ hs1 hs2 hp
    intro a b ha hb h1 h2
    have ha' := (List.mergeSort_perm _ _).mem_iff.mp ha
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at ha'
    obtain ⟨⟨x, hx, rfl⟩, hxi⟩ := ha'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have hy' := hmemS y hy
    simp only [decide_eq_true_eq] at h1 h2
    rw [(hG x hx).1] at h1 h2 hxi
    rw [(hG y hy'.1).1] at h1 h2
    rw [hci x hx y hy'.1 (Prod.ext (by omega) (by omega))]
  rw [key, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact (hG x (hmemS x hx).1).2

/-- `ev(st(T))` is `rect(st(T*))`, read row by row. -/
theorem evStd_eq_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    evStd (stdRows T) = rowsOf (rectE_ev n T) T.length := by
  obtain ⟨Z, hsZ, hrZ, -, -, hperm⟩ := haiman_jdt_admissible_cited n μ T hT
  have hrect := rectE_unprimed_ev n μ T hT
  obtain ⟨-, hs, hr, -⟩ := hT
  have hlenU : (unprimedSTab (stdRows T)).length = T.length := by
    simp [unprimedSTab, stdRows_eq_ev]
  have hcard : (cellsOf Z).length = (cellsOf T).length := by
    rw [cells_len_ev, cells_len_ev, hs, hsZ]
  rw [stdMarked_eq_ev] at hperm
  show absRows (shiftedEvac ((stdRows T).map List.length).sum (unprimedSTab (stdRows T))) = _
  rw [shiftedEvac_eq_ev, markE_eq_ev, hrect, hlenU]
  apply absRows_rowsOf_ev
  · intro e he
    refine ⟨rfl, ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp he)
    have := rk_lt_len_ev _ c hc
    show letterE_ev _ _ _ = _
    exact letterE_std_ev n μ T hs hr _ (by omega) (by omega)
  · intro e he f hf h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp he)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hf)
    rw [cInj_cellsOf_ev Z c hc d hd h]
-- END-EV:ev5

/-- Lemma (lem:evacinv), Step 4: `E(T)` is a canonical element of `MST_P(μ, n)` of reversed
  weight. By `haiman_jdt_admissible_cited`, `rect(st(T*))` is the standardization of a
  semistandard marked tableau `Z`; `E(T)` is its canonical form (`evac_eq_canL_ev`), which lies in
  `MST_P` by Lemma (lem:canon) (`canQ_mstp_ev`). -/
theorem admissible_step_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T)
    (hc : IsCanonical T) :
    InMSTP n μ.parts (shiftedEvac n T) ∧ IsCanonical (shiftedEvac n T) ∧
      (∀ k, 1 ≤ k → k ≤ n → wtL (absRows (shiftedEvac n T)) k = wtL (absRows T) (n + 1 - k)) := by
  have _ := hc
  obtain ⟨Z, hsZ, hrZ, hQ, hw, hperm⟩ := haiman_jdt_admissible_cited n μ T hT
  obtain ⟨hn, hs, hr, -⟩ := hT
  rw [evac_eq_canL_ev n μ T Z hs hsZ hr hrZ hw hperm]
  have hR := rep_canL_ev hn Z hsZ hrZ
  obtain ⟨hM, hC⟩ := canQ_mstp_ev _ (hQ hn)
  refine ⟨⟨hn, hR.shape, hR.range_ev, ?_⟩, (CanonEv.canon_iff_ev hR).mpr hC, fun k h1 h2 => ?_⟩
  · rw [hR.toFilling_eq_ev hn]
    simpa [SP.MSTPL, MSTP] using hM
  · rw [absRows_canL_ev]; exact hw k h1 h2

/-- Lemma (lem:evacinv), Steps 2–4: `st(E(T)) = ev(st(T))`. Both sides are `rect(st(T*))` read
  row by row: `stdRows_evac_ev` (Step 4, with `haiman_jdt_admissible_cited`) and `evStd_eq_ev`
  (Step 2, `st(T*) = (st T)*`). -/
theorem std_step_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) (hc : IsCanonical T) :
    stdRows (shiftedEvac n T) = evStd (stdRows T) := by
  have _ := hc
  exact (stdRows_evac_ev n μ T hT).trans (evStd_eq_ev n μ T hT).symm

/-- Used tacitly in Lemma (lem:evacinv): the standardization of a tableau of `MST_P(μ, n)` is a
  standard shifted tableau of shape `μ`. -/
theorem std_isStd_step_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    IsStdShifted_ev μ.parts (stdRows T) :=
  StdEv.std_isStd_ev n μ T hT

/-- Lemma (lem:evacinv), Step 1: a canonical tableau is determined by its
  standardization and its weight. -/
theorem canon_unique_step_ev (n : ℕ) (μ : SP) (T T' : STab) (hT : InMSTP n μ.parts T)
    (hT' : InMSTP n μ.parts T') (hc : IsCanonical T) (hc' : IsCanonical T')
    (hst : stdRows T = stdRows T') (hwt : ∀ k, wtL (absRows T) k = wtL (absRows T') k) :
    T = T' := by
  obtain ⟨-, hs, hr, -⟩ := hT
  obtain ⟨-, hs', hr', -⟩ := hT'
  exact StdEv.canon_unique_ev n T T' (hs.trans hs'.symm) hr hr' hc hc' hst hwt

theorem wt_out_ev (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) (k : ℕ)
    (hk : ¬ (1 ≤ k ∧ k ≤ n)) : wtL (absRows T) k = 0 := by
  obtain ⟨-, -, hr, -⟩ := hT
  unfold wtL
  apply List.sum_eq_zero
  intro x hx
  simp only [absRows, List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨row, hrow, rfl⟩ := hx
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact hk (hr row hrow e he)

end EvInvEv

/-- **Lemma (lem:evacinv).** `E` maps canonical `MST_P(μ, n)` to itself, reverses the weight,
  satisfies `st(E(T)) = ev(st(T))`, and is an involution. Proof in the note uses Haiman
  [Prop. 8.7, Cor. 6.3, Cor. 5.5, pp. 198–199] (cited). -/
theorem lem_evacinv (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) (hc : IsCanonical T) :
    InMSTP n μ.parts (shiftedEvac n T) ∧ IsCanonical (shiftedEvac n T) ∧
      (∀ k, 1 ≤ k → k ≤ n → wtL (absRows (shiftedEvac n T)) k = wtL (absRows T) (n + 1 - k)) ∧
      stdRows (shiftedEvac n T) = evStd (stdRows T) ∧
      shiftedEvac n (shiftedEvac n T) = T := by
  obtain ⟨hT1, hc1, hw1⟩ := EvInvEv.admissible_step_ev n μ T hT hc
  have hs1 := EvInvEv.std_step_ev n μ T hT hc
  refine ⟨hT1, hc1, hw1, hs1, ?_⟩
  obtain ⟨hT2, hc2, hw2⟩ := EvInvEv.admissible_step_ev n μ _ hT1 hc1
  have hs2 := EvInvEv.std_step_ev n μ _ hT1 hc1
  apply EvInvEv.canon_unique_step_ev n μ _ T hT2 hT hc2 hc
  · rw [hs2, hs1]
    exact (haiman_prop8_7_evStd_cited μ _ (EvInvEv.std_isStd_step_ev n μ T hT)).2
  · intro k
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [hw2 k hk.1 hk.2, hw1 (n + 1 - k) (by omega) (by omega)]
      congr 1; omega
    · rw [EvInvEv.wt_out_ev n μ _ hT2 k hk, EvInvEv.wt_out_ev n μ T hT k hk]

namespace HookEv

open CanonEv

variable {la μ : SP}

/-- The cells `u = (i, j)` (row, column) of `S` with `n + 1 - S(u) ≤ k`, with their entries: the
  cells of the skew tableau `Y` in the proof of Lemma (lem:hook). -/
def hookCells_ev (n k : ℕ) (S : OTab) : List ((ℕ × ℕ) × ℕ) :=
  ((List.range S.length).flatMap fun i =>
    ((S.getD i []).zipIdx).map fun e => ((i, i + e.2), e.1)).filter
      fun c => decide (n + 1 - c.2 ≤ k)

/-- Reading position of `u*` in `Y`: by increasing column of `u`, within a column bottom to top. -/
def rpY_ev (cs : List ((ℕ × ℕ) × ℕ)) (c : (ℕ × ℕ) × ℕ) : ℕ :=
  (cs.filter fun d => d.1.2 < c.1.2 ∨ (d.1.2 = c.1.2 ∧ d.1.1 > c.1.1)).length

/-- Label of `u*` in the standardization of `Y` (0-based): by decreasing `S(u)`, equal letters
  against the reading order. -/
def labY_ev (cs : List ((ℕ × ℕ) × ℕ)) (c : (ℕ × ℕ) × ℕ) : ℕ :=
  (cs.filter fun d => d.2 > c.2 ∨ (d.2 = c.2 ∧ rpY_ev cs d > rpY_ev cs c)).length

/-- The inverse `v⁻¹` of the reading word `v` of the standardization of `Y`: the reading
  positions (`+1`) of the cells in the order of their labels. -/
def vinv_ev (n k : ℕ) (S : OTab) : List ℕ :=
  let cs := hookCells_ev n k S
  (List.range cs.length).map fun l =>
    match cs.find? (fun c => labY_ev cs c == l) with
    | some c => rpY_ev cs c + 1
    | none => 0

/-! #### Shifted jeu de taquin and restriction to an initial segment of labels (`_rs`) -/

theorem lk_mem_rs (L : LTab) (c : ℕ × ℕ) (a : ℕ) (h : lk L c = some a) : (c, a) ∈ L := by
  unfold lk at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  have h3 : e.1 = c := by simpa using h2
  rw [← h3]; exact h1

theorem lk_none_rs (L : LTab) (c : ℕ × ℕ) (h : c ∉ L.map (·.1)) : lk L c = none := by
  unfold lk
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he h2
  exact h (List.mem_map.2 ⟨e, he, by simpa using h2⟩)

theorem not_mem_of_lk_rs (L : LTab) (c : ℕ × ℕ) (h : lk L c = none) : c ∉ L.map (·.1) := by
  unfold lk at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  intro hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  exact h e he (by simp)

theorem lab_unique_rs (L : LTab) (hnd : (L.map (·.1)).Nodup) (c : ℕ × ℕ) (a b : ℕ)
    (ha : (c, a) ∈ L) (hb : (c, b) ∈ L) : a = b := by
  have := List.inj_on_of_nodup_map hnd ha hb rfl
  exact (Prod.mk.inj this).2

theorem lk_eq_rs (L : LTab) (hnd : (L.map (·.1)).Nodup) (c : ℕ × ℕ) (a : ℕ) (h : (c, a) ∈ L) :
    lk L c = some a := by
  cases h1 : lk L c with
  | none => exact absurd (List.mem_map.2 ⟨_, h, rfl⟩) (not_mem_of_lk_rs L c h1)
  | some b => rw [lab_unique_rs L hnd c a b h (lk_mem_rs L c b h1)]

theorem lk_filter_rs (L : LTab) (hnd : (L.map (·.1)).Nodup) (m : ℕ) (c : ℕ × ℕ) :
    lk (L.filter fun e => decide (e.2 ≤ m)) c = (lk L c).filter (fun a => decide (a ≤ m)) := by
  have hnd' : ((L.filter fun e => decide (e.2 ≤ m)).map (·.1)).Nodup :=
    hnd.sublist (List.filter_sublist.map _)
  cases h1 : lk L c with
  | none =>
    simp only [Option.filter_none]
    apply lk_none_rs
    intro hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    exact not_mem_of_lk_rs L _ h1 (List.mem_map.2 ⟨e, (List.mem_filter.1 he).1, rfl⟩)
  | some a =>
    have ha := lk_mem_rs L c a h1
    by_cases hp : a ≤ m
    · simp only [Option.filter_some, hp, decide_true, ite_true]
      exact lk_eq_rs _ hnd' c a (List.mem_filter.2 ⟨ha, by simpa using hp⟩)
    · simp only [Option.filter_some, hp, decide_false, Bool.false_eq_true, ite_false]
      apply lk_none_rs
      intro hc
      obtain ⟨e, he, hec⟩ := List.mem_map.1 hc
      obtain ⟨heL, hem⟩ := List.mem_filter.1 he
      have h2 : (c, e.2) ∈ L := by rw [← hec]; exact heL
      have h3 := lab_unique_rs L hnd c _ _ h2 ha
      simp only [decide_eq_true_eq] at hem
      omega

theorem mem_erase_rs (L : LTab) (c : ℕ × ℕ) (e : (ℕ × ℕ) × ℕ) :
    e ∈ eraseCell L c ↔ e ∈ L ∧ e.1 ≠ c := by
  unfold eraseCell; simp [List.mem_filter]

theorem mem_erase_cells_rs (L : LTab) (c x : ℕ × ℕ) :
    x ∈ (eraseCell L c).map (·.1) ↔ x ∈ L.map (·.1) ∧ x ≠ c := by
  simp only [List.mem_map, mem_erase_rs]
  constructor
  · rintro ⟨e, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨e, h1, rfl⟩, h2⟩
  · rintro ⟨⟨e, h1, rfl⟩, h2⟩; exact ⟨e, ⟨h1, h2⟩, rfl⟩

/-- The next step of a slide with hole `c`: the cell the hole moves to, with its label. -/
def nxt_rs (L : LTab) (c : ℕ × ℕ) : Option ((ℕ × ℕ) × ℕ) :=
  match lk L (c.1, c.2 + 1), (if c.1 + 1 ≤ c.2 then lk L (c.1 + 1, c.2) else none) with
  | none, none => none
  | some a, none => some ((c.1, c.2 + 1), a)
  | none, some b => some ((c.1 + 1, c.2), b)
  | some a, some b => if a < b then some ((c.1, c.2 + 1), a) else some ((c.1 + 1, c.2), b)

theorem slide_succ_rs (f : ℕ) (L : LTab) (c : ℕ × ℕ) :
    slide (f + 1) L c =
      match nxt_rs L c with
      | none => L
      | some e => slide f ((c, e.2) :: eraseCell L e.1) e.1 := by
  obtain ⟨i, j⟩ := c
  rw [slide]
  unfold nxt_rs
  dsimp only
  cases lk L (i, j + 1) <;> cases (if i + 1 ≤ j then lk L (i + 1, j) else none) <;> dsimp only
  split <;> rfl

theorem nxt_spec_rs (L : LTab) (c : ℕ × ℕ) (e : (ℕ × ℕ) × ℕ) (h : nxt_rs L c = some e) :
    lk L e.1 = some e.2 ∧
    ((e.1 = (c.1, c.2 + 1) ∧ ∀ b, c.1 + 1 ≤ c.2 → lk L (c.1 + 1, c.2) = some b → e.2 < b) ∨
     (e.1 = (c.1 + 1, c.2) ∧ c.1 + 1 ≤ c.2 ∧ ∀ a, lk L (c.1, c.2 + 1) = some a → e.2 ≤ a)) := by
  unfold nxt_rs at h
  by_cases hd : c.1 + 1 ≤ c.2
  · simp only [hd, ite_true] at h
    cases h1 : lk L (c.1, c.2 + 1) with
    | none =>
      cases h2 : lk L (c.1 + 1, c.2) with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        exact ⟨h2, Or.inr ⟨rfl, hd, fun a ha => by simp at ha⟩⟩
    | some a =>
      cases h2 : lk L (c.1 + 1, c.2) with
      | none =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        exact ⟨h1, Or.inl ⟨rfl, fun b _ hb => by simp at hb⟩⟩
      | some b =>
        simp only [h1, h2] at h
        by_cases hab : a < b
        · simp only [hab, ite_true, Option.some.injEq] at h
          subst h
          exact ⟨h1, Or.inl ⟨rfl, fun b' _ hb => by simp at hb; omega⟩⟩
        · simp only [hab, ite_false, Option.some.injEq] at h
          subst h
          exact ⟨h2, Or.inr ⟨rfl, hd, fun a' ha => by simp at ha; omega⟩⟩
  · simp only [hd, ite_false] at h
    cases h1 : lk L (c.1, c.2 + 1) with
    | none => simp [h1] at h
    | some a =>
      simp only [h1, Option.some.injEq] at h
      subst h
      exact ⟨h1, Or.inl ⟨rfl, fun b hb _ => absurd hb hd⟩⟩

theorem nxt_none_rs (L : LTab) (c : ℕ × ℕ) (h : nxt_rs L c = none) :
    lk L (c.1, c.2 + 1) = none ∧ (c.1 + 1 ≤ c.2 → lk L (c.1 + 1, c.2) = none) := by
  unfold nxt_rs at h
  by_cases hd : c.1 + 1 ≤ c.2
  · simp only [hd, ite_true] at h
    cases h1 : lk L (c.1, c.2 + 1) <;> cases h2 : lk L (c.1 + 1, c.2) <;>
      simp only [h1, h2] at h
    · exact ⟨rfl, fun _ => rfl⟩
    · simp at h
    · simp at h
    · split at h <;> simp at h
  · simp only [hd, ite_false] at h
    cases h1 : lk L (c.1, c.2 + 1) <;> simp only [h1] at h
    · exact ⟨rfl, fun h' => absurd h' hd⟩
    · simp at h

theorem nxt_filter_rs (L : LTab) (hnd : (L.map (·.1)).Nodup) (m : ℕ) (c : ℕ × ℕ) :
    nxt_rs (L.filter fun e => decide (e.2 ≤ m)) c =
      (nxt_rs L c).filter (fun e => decide (e.2 ≤ m)) := by
  unfold nxt_rs
  rw [lk_filter_rs L hnd, lk_filter_rs L hnd]
  by_cases hd : c.1 + 1 ≤ c.2
  · simp only [hd, ite_true]
    cases h1 : lk L (c.1, c.2 + 1) with
    | none =>
      cases h2 : lk L (c.1 + 1, c.2) with
      | none => simp
      | some b => by_cases hb : b ≤ m <;> simp [Option.filter_some, hb]
    | some a =>
      cases h2 : lk L (c.1 + 1, c.2) with
      | none => by_cases ha : a ≤ m <;> simp [Option.filter_some, ha]
      | some b =>
        by_cases ha : a ≤ m <;> by_cases hb : b ≤ m <;> by_cases hab : a < b <;>
          simp [Option.filter_some, ha, hb, hab] <;> omega
  · simp only [hd, ite_false]
    cases h1 : lk L (c.1, c.2 + 1) with
    | none => simp
    | some a => by_cases ha : a ≤ m <;> simp [Option.filter_some, ha]

/-- Labels increase from north-west to south-east. -/
def Mono_rs (L : LTab) : Prop :=
  ∀ e ∈ L, ∀ f ∈ L, e.1.1 ≤ f.1.1 → e.1.2 ≤ f.1.2 → e.1 ≠ f.1 → e.2 < f.2

/-- Distinct entries have distinct labels. -/
def LabInj_rs (L : LTab) : Prop := ∀ e ∈ L, ∀ f ∈ L, e.2 = f.2 → e = f

/-- Once every label weakly south-east of the hole exceeds `m`, the slide no longer touches
  the labels `≤ m`. -/
theorem slide_big_rs (m : ℕ) : ∀ (f : ℕ) (L : LTab) (c : ℕ × ℕ),
    (∀ e ∈ L, c.1 ≤ e.1.1 → c.2 ≤ e.1.2 → m < e.2) →
    (slide f L c).filter (fun e => decide (e.2 ≤ m)) = L.filter (fun e => decide (e.2 ≤ m)) := by
  intro f
  induction f with
  | zero => intro L c _; rw [slide]
  | succ f ih =>
    intro L c hG
    rw [slide_succ_rs]
    cases h : nxt_rs L c with
    | none => rfl
    | some e =>
      dsimp only
      obtain ⟨hlk, hpos⟩ := nxt_spec_rs L c e h
      have hmem := lk_mem_rs L _ _ hlk
      have hse : c.1 ≤ e.1.1 ∧ c.2 ≤ e.1.2 := by
        rcases hpos with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp
      have hem : m < e.2 := hG _ hmem hse.1 hse.2
      rw [ih]
      · rw [List.filter_cons_of_neg (by simpa using hem)]
        unfold eraseCell
        rw [List.filter_filter]
        apply List.filter_congr
        intro x hx
        by_cases hxc : x.1 = e.1
        · have := hG x hx (by rw [hxc]; exact hse.1) (by rw [hxc]; exact hse.2)
          have h4 : ¬ x.2 ≤ m := by omega
          simp [hxc, h4]
        · simp [hxc]
      · intro x hx h1 h2
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hem
        · exact hG x ((mem_erase_rs _ _ _).1 hx).1 (by omega) (by omega)

/-- Invariant for the restriction of one slide: distinct cells, the hole is empty, and the
  labels weakly south-east of the hole increase. -/
def VInv_rs (L : LTab) (c : ℕ × ℕ) : Prop :=
  (L.map (·.1)).Nodup ∧ c ∉ L.map (·.1) ∧
  ∀ e ∈ L, ∀ f ∈ L, c.1 ≤ e.1.1 → c.2 ≤ e.1.2 → e.1.1 ≤ f.1.1 → e.1.2 ≤ f.1.2 → e.1 ≠ f.1 →
    e.2 < f.2

theorem nxt_ne_rs (L : LTab) (c : ℕ × ℕ) (e : (ℕ × ℕ) × ℕ) (h : nxt_rs L c = some e) :
    e.1 ≠ c ∧ c.1 ≤ e.1.1 ∧ c.2 ≤ e.1.2 ∧ (c.1 < e.1.1 ∨ c.2 < e.1.2) := by
  obtain ⟨_, hpos⟩ := nxt_spec_rs L c e h
  rcases hpos with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
    refine ⟨fun h2 => ?_, le_refl _, by simp, Or.inr (by simp)⟩
    have := congrArg Prod.snd h2
    simp at this
  · rw [h1]
    refine ⟨fun h2 => ?_, by simp, le_refl _, Or.inl (by simp)⟩
    have := congrArg Prod.fst h2
    simp at this

theorem vinv_step_rs (L : LTab) (c : ℕ × ℕ) (hV : VInv_rs L c) (e : (ℕ × ℕ) × ℕ)
    (h : nxt_rs L c = some e) : VInv_rs ((c, e.2) :: eraseCell L e.1) e.1 := by
  obtain ⟨hnd, hc, hmono⟩ := hV
  obtain ⟨hne, hs1, hs2, hs3⟩ := nxt_ne_rs L c e h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hx => hc ((mem_erase_cells_rs _ _ _).1 hx).1,
      hnd.sublist (List.filter_sublist.map _)⟩
  · rw [List.map_cons, List.mem_cons]
    rintro (h1 | h1)
    · exact hne h1
    · exact ((mem_erase_cells_rs _ _ _).1 h1).2 rfl
  · intro x hx y hy h1 h2 h3 h4 h5
    have hxL : x ∈ L := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exfalso; dsimp only at h1 h2; omega
      · exact ((mem_erase_rs _ _ _).1 hx).1
    have hyL : y ∈ L := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exfalso; dsimp only at h3 h4; omega
      · exact ((mem_erase_rs _ _ _).1 hy).1
    exact hmono x hxL y hyL (by omega) (by omega) h3 h4 h5

/-- **Restriction commutes with a slide** (the note's own step in Lemma (lem:hook)). -/
theorem slide_restrict_rs (m : ℕ) : ∀ (f : ℕ) (L : LTab) (c : ℕ × ℕ), VInv_rs L c →
    (slide f L c).filter (fun e => decide (e.2 ≤ m)) =
      slide f (L.filter fun e => decide (e.2 ≤ m)) c := by
  intro f
  induction f with
  | zero => intro L c _; rw [slide, slide]
  | succ f ih =>
    intro L c hV
    rw [slide_succ_rs, slide_succ_rs, nxt_filter_rs L hV.1]
    cases h : nxt_rs L c with
    | none => rfl
    | some e =>
      obtain ⟨hlk, _⟩ := nxt_spec_rs L c e h
      have hmem := lk_mem_rs L _ _ hlk
      obtain ⟨hne, hs1, hs2, hs3⟩ := nxt_ne_rs L c e h
      by_cases hem : e.2 ≤ m
      · simp only [Option.filter_some, hem, decide_true, ite_true]
        rw [ih _ _ (vinv_step_rs L c hV e h), List.filter_cons_of_pos (by simpa using hem)]
        congr 2
        unfold eraseCell
        rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr
        intro x _
        rw [Bool.and_comm]
      · simp only [Option.filter_some, hem, decide_false, Bool.false_eq_true, ite_false]
        rw [slide_big_rs]
        · rw [List.filter_cons_of_neg (by simpa using hem)]
          unfold eraseCell
          rw [List.filter_filter]
          apply List.filter_congr
          intro x hx
          by_cases hxc : x.1 = e.1
          · have h2 : (e.1, x.2) ∈ L := by rw [← hxc]; exact hx
            have h3 := lab_unique_rs L hV.1 _ _ _ h2 hmem
            have h4 : ¬ x.2 ≤ m := by omega
            simp [hxc, h4]
          · simp [hxc]
        · intro x hx h1 h2
          rcases List.mem_cons.1 hx with rfl | hx
          · dsimp only; omega
          · obtain ⟨hxL, hxc⟩ := (mem_erase_rs _ _ _).1 hx
            have := hV.2.2 _ hmem x hxL hs1 hs2 h1 h2 (Ne.symm hxc)
            dsimp only at this
            omega

/-- Number of entries weakly south-east of the hole: a bound for the length of a slide. -/
def seLen_rs (L : LTab) (c : ℕ × ℕ) : ℕ :=
  (L.filter fun e => decide (c.1 ≤ e.1.1 ∧ c.2 ≤ e.1.2)).length

theorem filter_len_lt_rs {α : Type*} (l : List α) (p q : α → Bool) (x : α) (hx : x ∈ l)
    (hq : q x = true) (hp : p x = false) (himp : ∀ y ∈ l, p y = true → q y = true) :
    (l.filter p).length < (l.filter q).length := by
  have h1 : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro y hy
    by_cases hpy : p y = true
    · simp [hpy, himp y hy hpy]
    · simp [hpy]
  rw [h1]
  apply List.length_filter_lt_length_iff_exists.2
  exact ⟨x, List.mem_filter.2 ⟨hx, hq⟩, by simp [hp]⟩

theorem seLen_le_rs (L : LTab) (c : ℕ × ℕ) : seLen_rs L c ≤ L.length :=
  List.length_filter_le _ _

theorem seLen_step_rs (L : LTab) (c : ℕ × ℕ) (e : (ℕ × ℕ) × ℕ) (h : nxt_rs L c = some e) :
    seLen_rs ((c, e.2) :: eraseCell L e.1) e.1 < seLen_rs L c := by
  obtain ⟨hlk, _⟩ := nxt_spec_rs L c e h
  have hmem := lk_mem_rs L _ _ hlk
  obtain ⟨hne, hs1, hs2, hs3⟩ := nxt_ne_rs L c e h
  unfold seLen_rs
  rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
  unfold eraseCell
  rw [List.filter_filter]
  apply filter_len_lt_rs L _ _ (e.1, e.2) hmem
  · simp only [decide_eq_true_eq]; exact ⟨hs1, hs2⟩
  · simp
  · intro y _ hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
    omega

theorem slide_fuel_rs : ∀ (f g : ℕ) (L : LTab) (c : ℕ × ℕ), seLen_rs L c < f → seLen_rs L c < g →
    slide f L c = slide g L c := by
  intro f
  induction f with
  | zero => intro g L c h; omega
  | succ f ih =>
    intro g L c hf hg
    cases g with
    | zero => omega
    | succ g =>
      rw [slide_succ_rs, slide_succ_rs]
      cases h : nxt_rs L c with
      | none => rfl
      | some e =>
        have := seLen_step_rs L c e h
        exact ih g _ _ (by omega) (by omega)

/-- Invariant of a slide: the cells of `L` together with the hole `c` form the fixed set `D`,
  the labels of `L` increase to the south-east and are distinct. -/
structure SlideInv_rs (D : ℕ × ℕ → Prop) (L : LTab) (c : ℕ × ℕ) : Prop where
  nd : (L.map (·.1)).Nodup
  hole : c ∉ L.map (·.1)
  dom : ∀ x, D x ↔ (x = c ∨ x ∈ L.map (·.1))
  mono : Mono_rs L
  inj : LabInj_rs L

theorem slideInv_step_rs (D : ℕ × ℕ → Prop)
    (hrow : ∀ i j1 j2 j3, D (i, j1) → D (i, j3) → j1 ≤ j2 → j2 ≤ j3 → D (i, j2))
    (hcol : ∀ j i1 i2 i3, D (i1, j) → D (i3, j) → i1 ≤ i2 → i2 ≤ i3 → D (i2, j))
    (hdiag : ∀ x, D x → x.1 ≤ x.2)
    (L : LTab) (c : ℕ × ℕ) (hJ : SlideInv_rs D L c) (e : (ℕ × ℕ) × ℕ)
    (h : nxt_rs L c = some e) : SlideInv_rs D ((c, e.2) :: eraseCell L e.1) e.1 := by
  obtain ⟨hlk, hpos⟩ := nxt_spec_rs L c e h
  have hmem : (e.1, e.2) ∈ L := lk_mem_rs L _ _ hlk
  have hecell : e.1 ∈ L.map (·.1) := List.mem_map.2 ⟨_, hmem, rfl⟩
  obtain ⟨hne, hs1, hs2, hs3⟩ := nxt_ne_rs L c e h
  have hDc : D c := (hJ.dom c).2 (Or.inl rfl)
  -- every entry weakly south-east of the hole, other than the one that moves, has a larger label
  have key : ∀ y ∈ L, c.1 ≤ y.1.1 → c.2 ≤ y.1.2 → y.1 ≠ e.1 → e.2 < y.2 := by
    intro y hy h1 h2 hyc
    have hDy : D y.1 := (hJ.dom _).2 (Or.inr (List.mem_map.2 ⟨_, hy, rfl⟩))
    have hyne : y.1 ≠ c := fun h3 => hJ.hole (h3 ▸ List.mem_map.2 ⟨_, hy, rfl⟩)
    rcases hpos with ⟨hc', hdn⟩ | ⟨hc', hd, hrt⟩
    · by_cases hy2 : c.2 + 1 ≤ y.1.2
      · exact hJ.mono _ hmem y hy (by rw [hc']; exact h1) (by rw [hc']; exact hy2)
          (Ne.symm hyc)
      · have hyj : y.1.2 = c.2 := by omega
        have hyi : c.1 + 1 ≤ y.1.1 := by
          by_contra hcon
          exact hyne (Prod.ext (by omega) hyj)
        have hdg := hdiag _ hDy
        have hD1 : D (c.1 + 1, c.2) :=
          hcol c.2 c.1 (c.1 + 1) y.1.1 hDc (by rw [← hyj]; exact hDy) (by omega) hyi
        rcases (hJ.dom _).1 hD1 with h3 | h3
        · have := congrArg Prod.fst h3
          simp at this
        · obtain ⟨z, hz, hz1⟩ := List.mem_map.1 h3
          have hz' : ((c.1 + 1, c.2), z.2) ∈ L := by rw [← hz1]; exact hz
          have h4 := hdn z.2 (by omega) (lk_eq_rs L hJ.nd _ _ hz')
          by_cases h5 : y.1 = (c.1 + 1, c.2)
          · have h6 : ((c.1 + 1, c.2), y.2) ∈ L := by rw [← h5]; exact hy
            rw [lab_unique_rs L hJ.nd _ _ _ h6 hz']
            exact h4
          · have := hJ.mono z hz y hy (by rw [hz1]; exact hyi) (by rw [hz1]; exact h2)
              (by rw [hz1]; exact Ne.symm h5)
            omega
    · by_cases hy1 : c.1 + 1 ≤ y.1.1
      · exact hJ.mono _ hmem y hy (by rw [hc']; exact hy1) (by rw [hc']; exact h2)
          (Ne.symm hyc)
      · have hyi : y.1.1 = c.1 := by omega
        have hyj : c.2 + 1 ≤ y.1.2 := by
          by_contra hcon
          exact hyne (Prod.ext hyi (by omega))
        have hD1 : D (c.1, c.2 + 1) :=
          hrow c.1 c.2 (c.2 + 1) y.1.2 hDc (by rw [← hyi]; exact hDy) (by omega) hyj
        rcases (hJ.dom _).1 hD1 with h3 | h3
        · have := congrArg Prod.snd h3
          simp at this
        · obtain ⟨z, hz, hz1⟩ := List.mem_map.1 h3
          have hz' : ((c.1, c.2 + 1), z.2) ∈ L := by rw [← hz1]; exact hz
          have h4 := hrt z.2 (lk_eq_rs L hJ.nd _ _ hz')
          have h4' : e.2 ≠ z.2 := by
            intro h7
            have h8 := hJ.inj _ hmem _ hz' h7
            have h9 := congrArg (fun t => t.1.1) h8
            simp only [hc'] at h9
            omega
          by_cases h5 : y.1 = (c.1, c.2 + 1)
          · have h6 : ((c.1, c.2 + 1), y.2) ∈ L := by rw [← h5]; exact hy
            rw [lab_unique_rs L hJ.nd _ _ _ h6 hz']
            omega
          · have := hJ.mono z hz y hy (by rw [hz1]; exact h1) (by rw [hz1]; exact hyj)
              (by rw [hz1]; exact Ne.symm h5)
            omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hx => hJ.hole ((mem_erase_cells_rs _ _ _).1 hx).1,
      hJ.nd.sublist (List.filter_sublist.map _)⟩
  · rw [List.map_cons, List.mem_cons]
    rintro (h1 | h1)
    · exact hne h1
    · exact ((mem_erase_cells_rs _ _ _).1 h1).2 rfl
  · intro x
    rw [hJ.dom x, List.map_cons, List.mem_cons, mem_erase_cells_rs]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (Or.inl h1)
      · by_cases hx : x = e.1
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨h1, hx⟩)
    · rintro (h1 | h1 | ⟨h1, _⟩)
      · exact Or.inr (h1 ▸ hecell)
      · exact Or.inl h1
      · exact Or.inr h1
  · intro x hx y hy h1 h2 h3
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd rfl h3
      · obtain ⟨hyL, hyc⟩ := (mem_erase_rs _ _ _).1 hy
        exact key y hyL h1 h2 hyc
    · obtain ⟨hxL, hxc⟩ := (mem_erase_rs _ _ _).1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · have h1' : x.1.1 ≤ c.1 := h1
        have h2' : x.1.2 ≤ c.2 := h2
        exact hJ.mono x hxL (e.1, e.2) hmem (show x.1.1 ≤ e.1.1 by omega) (show x.1.2 ≤ e.1.2 by omega) hxc
      · exact hJ.mono x hxL y ((mem_erase_rs _ _ _).1 hy).1 h1 h2 h3
  · intro x hx y hy hxy
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · obtain ⟨hyL, hyc⟩ := (mem_erase_rs _ _ _).1 hy
        have := hJ.inj _ hmem y hyL hxy
        exact absurd (congrArg Prod.fst this).symm hyc
    · obtain ⟨hxL, hxc⟩ := (mem_erase_rs _ _ _).1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · have := hJ.inj _ hmem x hxL hxy.symm
        exact absurd (congrArg Prod.fst this).symm hxc
      · exact hJ.inj x hxL y ((mem_erase_rs _ _ _).1 hy).1 hxy

/-- With enough fuel a slide ends in an outer corner of `D`, and the invariant holds there. -/
theorem slide_end_rs (D : ℕ × ℕ → Prop)
    (hrow : ∀ i j1 j2 j3, D (i, j1) → D (i, j3) → j1 ≤ j2 → j2 ≤ j3 → D (i, j2))
    (hcol : ∀ j i1 i2 i3, D (i1, j) → D (i3, j) → i1 ≤ i2 → i2 ≤ i3 → D (i2, j))
    (hdiag : ∀ x, D x → x.1 ≤ x.2) :
    ∀ (f : ℕ) (L : LTab) (c : ℕ × ℕ), SlideInv_rs D L c → seLen_rs L c < f →
      ∃ ce, SlideInv_rs D (slide f L c) ce ∧ ¬ D (ce.1, ce.2 + 1) ∧ ¬ D (ce.1 + 1, ce.2) := by
  intro f
  induction f with
  | zero => intro L c _ h; omega
  | succ f ih =>
    intro L c hJ hf
    rw [slide_succ_rs]
    cases h : nxt_rs L c with
    | none =>
      obtain ⟨h1, h2⟩ := nxt_none_rs L c h
      refine ⟨c, hJ, fun hD => ?_, fun hD => ?_⟩
      · rcases (hJ.dom _).1 hD with h3 | h3
        · have := congrArg Prod.snd h3
          simp at this
        · exact not_mem_of_lk_rs L _ h1 h3
      · have hd := hdiag _ hD
        rcases (hJ.dom _).1 hD with h3 | h3
        · have := congrArg Prod.fst h3
          simp at this
        · exact not_mem_of_lk_rs L _ (h2 hd) h3
    | some e =>
      have := seLen_step_rs L c e h
      exact ih _ _ (slideInv_step_rs D hrow hcol hdiag L c hJ e h) (by omega)

theorem left_iter_rs (P : ℕ × ℕ → Prop) (h : ∀ i j, P (i, j + 1) → i ≤ j → P (i, j)) (i j : ℕ)
    (hP : P (i, j)) : ∀ d j', j' + d = j → i ≤ j' → P (i, j') := by
  intro d
  induction d with
  | zero => intro j' h1 _; have : j' = j := by omega
            rw [this]; exact hP
  | succ d ih =>
    intro j' h1 h2
    exact h i j' (ih (j' + 1) (by omega) (by omega)) h2

theorem up_iter_rs (P : ℕ × ℕ → Prop) (h : ∀ i j, P (i + 1, j) → P (i, j)) (i j : ℕ)
    (hP : P (i, j)) : ∀ d i', i' + d = i → P (i', j) := by
  intro d
  induction d with
  | zero => intro i' h1; have : i' = i := by omega
            rw [this]; exact hP
  | succ d ih =>
    intro i' h1
    exact h i' j (ih (i' + 1) (by omega))

/-- Invariant of `rectify`: `inner` and `inner ∪ cells(L)` are shifted diagrams, and the labels
  of `L` increase to the south-east. -/
structure RectInv_rs (L : LTab) (inner : List (ℕ × ℕ)) : Prop where
  nd : (L.map (·.1)).Nodup
  ind : inner.Nodup
  disj : ∀ x ∈ inner, x ∉ L.map (·.1)
  diagL : ∀ x ∈ L.map (·.1), x.1 ≤ x.2
  diagI : ∀ x ∈ inner, x.1 ≤ x.2
  mono : Mono_rs L
  inj : LabInj_rs L
  innerL : ∀ i j, (i, j + 1) ∈ inner → i ≤ j → (i, j) ∈ inner
  innerU : ∀ i j, (i + 1, j) ∈ inner → (i, j) ∈ inner
  outerL : ∀ i j, ((i, j + 1) ∈ inner ∨ (i, j + 1) ∈ L.map (·.1)) → i ≤ j →
    ((i, j) ∈ inner ∨ (i, j) ∈ L.map (·.1))
  outerU : ∀ i j, ((i + 1, j) ∈ inner ∨ (i + 1, j) ∈ L.map (·.1)) →
    ((i, j) ∈ inner ∨ (i, j) ∈ L.map (·.1))

theorem rectInv_slideInv_rs (L : LTab) (inner : List (ℕ × ℕ)) (hK : RectInv_rs L inner)
    (c : ℕ × ℕ) (hc : c ∈ inner) (hr : (c.1, c.2 + 1) ∉ inner) (hd : (c.1 + 1, c.2) ∉ inner) :
    (∀ i j1 j2 j3, (fun x => x = c ∨ x ∈ L.map (·.1)) (i, j1) →
      (fun x => x = c ∨ x ∈ L.map (·.1)) (i, j3) → j1 ≤ j2 → j2 ≤ j3 →
      (fun x => x = c ∨ x ∈ L.map (·.1)) (i, j2)) ∧
    (∀ j i1 i2 i3, (fun x => x = c ∨ x ∈ L.map (·.1)) (i1, j) →
      (fun x => x = c ∨ x ∈ L.map (·.1)) (i3, j) → i1 ≤ i2 → i2 ≤ i3 →
      (fun x => x = c ∨ x ∈ L.map (·.1)) (i2, j)) ∧
    (∀ x, (fun x => x = c ∨ x ∈ L.map (·.1)) x → x.1 ≤ x.2) ∧
    SlideInv_rs (fun x => x = c ∨ x ∈ L.map (·.1)) L c := by
  have hU : ∀ x, (x = c ∨ x ∈ L.map (·.1)) → (x ∈ inner ∨ x ∈ L.map (·.1)) := by
    rintro x (rfl | h)
    · exact Or.inl hc
    · exact Or.inr h
  have hdg : ∀ x, (x = c ∨ x ∈ L.map (·.1)) → x.1 ≤ x.2 := by
    rintro x (rfl | h)
    · exact hK.diagI _ hc
    · exact hK.diagL _ h
  have hin : ∀ x, (x = c ∨ x ∈ L.map (·.1)) → x ∈ inner → x = c := by
    rintro x (rfl | h) h2
    · rfl
    · exact absurd h (hK.disj _ h2)
  refine ⟨?_, ?_, hdg, ⟨hK.nd, hK.disj c hc, fun x => Iff.rfl, hK.mono, hK.inj⟩⟩
  · intro i j1 j2 j3 h1 h3 h12 h23
    have hi1 : i ≤ j1 := hdg _ h1
    have hU2 := left_iter_rs (fun x => x ∈ inner ∨ x ∈ L.map (·.1)) hK.outerL i j3 (hU _ h3)
      (j3 - j2) j2 (by omega) (by omega)
    rcases hU2 with h2 | h2
    · have h1i := left_iter_rs (· ∈ inner) hK.innerL i j2 h2 (j2 - j1) j1 (by omega) hi1
      have h1c := hin _ h1 h1i
      by_cases hj : j1 = j2
      · rw [← hj]; exact h1
      · exfalso
        have := left_iter_rs (· ∈ inner) hK.innerL i j2 h2 (j2 - (j1 + 1)) (j1 + 1) (by omega)
          (by omega)
        apply hr
        rw [← h1c]
        exact this
    · exact Or.inr h2
  · intro j i1 i2 i3 h1 h3 h12 h23
    have hU2 := up_iter_rs (fun x => x ∈ inner ∨ x ∈ L.map (·.1)) hK.outerU i3 j (hU _ h3)
      (i3 - i2) i2 (by omega)
    rcases hU2 with h2 | h2
    · have h1i := up_iter_rs (· ∈ inner) hK.innerU i2 j h2 (i2 - i1) i1 (by omega)
      have h1c := hin _ h1 h1i
      by_cases hi : i1 = i2
      · rw [← hi]; exact h1
      · exfalso
        have := up_iter_rs (· ∈ inner) hK.innerU i2 j h2 (i2 - (i1 + 1)) (i1 + 1) (by omega)
        apply hd
        rw [← h1c]
        exact this
    · exact Or.inr h2

theorem rectInv_step_rs (L : LTab) (inner : List (ℕ × ℕ)) (hK : RectInv_rs L inner)
    (c : ℕ × ℕ) (hc : c ∈ inner) (hr : (c.1, c.2 + 1) ∉ inner) (hd : (c.1 + 1, c.2) ∉ inner)
    (f : ℕ) (hf : L.length < f) : RectInv_rs (slide f L c) (inner.erase c) := by
  obtain ⟨hrow, hcol, hdg, hJ⟩ := rectInv_slideInv_rs L inner hK c hc hr hd
  obtain ⟨ce, hE, hce1, hce2⟩ := slide_end_rs _ hrow hcol hdg f L c hJ
    (lt_of_le_of_lt (seLen_le_rs L c) hf)
  have hmemE : ∀ x, x ∈ (slide f L c).map (·.1) → (x = c ∨ x ∈ L.map (·.1)) :=
    fun x hx => (hE.dom x).2 (Or.inr hx)
  have hme : ∀ x, x ∈ inner.erase c ↔ x ∈ inner ∧ x ≠ c := by
    intro x
    rw [hK.ind.mem_erase_iff]
    tauto
  -- the cells of `inner ∪ cells(L)` other than the final hole
  have hU' : ∀ x, (x ∈ inner.erase c ∨ x ∈ (slide f L c).map (·.1)) ↔
      ((x ∈ inner ∨ x ∈ L.map (·.1)) ∧ x ≠ ce) := by
    intro x
    constructor
    · rintro (h | h)
      · obtain ⟨h1, h2⟩ := (hme x).1 h
        refine ⟨Or.inl h1, fun h3 => ?_⟩
        rcases (hE.dom ce).1 ((hE.dom ce).2 (Or.inl rfl)) with _ | _
        rcases (hJ.dom ce).1 ((hE.dom ce).2 (Or.inl rfl)) with h4 | h4
        · exact h2 (h3.trans h4)
        · exact hK.disj x h1 (h3 ▸ h4)
        rcases (hJ.dom ce).1 ((hE.dom ce).2 (Or.inl rfl)) with h4 | h4
        · exact h2 (h3.trans h4)
        · exact hK.disj x h1 (h3 ▸ h4)
      · refine ⟨?_, fun h3 => hE.hole (h3 ▸ h)⟩
        rcases hmemE x h with rfl | h1
        · exact Or.inl hc
        · exact Or.inr h1
    · rintro ⟨h | h, h2⟩
      · by_cases hxc : x = c
        · right
          rcases (hE.dom x).1 (Or.inl hxc) with h3 | h3
          · exact absurd h3 h2
          · exact h3
        · exact Or.inl ((hme x).2 ⟨h, hxc⟩)
      · right
        rcases (hE.dom x).1 (Or.inr h) with h3 | h3
        · exact absurd h3 h2
        · exact h3
  have hceD : ce = c ∨ ce ∈ L.map (·.1) := (hE.dom ce).2 (Or.inl rfl)
  have hce_in : ce ∈ inner → ce = c := by
    intro h
    rcases hceD with h1 | h1
    · exact h1
    · exact absurd h1 (hK.disj _ h)
  refine ⟨hE.nd, hK.ind.erase c, ?_, ?_, ?_, hE.mono, hE.inj, ?_, ?_, ?_, ?_⟩
  · intro x hx hx2
    obtain ⟨h1, h2⟩ := (hme x).1 hx
    rcases hmemE x hx2 with h3 | h3
    · exact h2 h3
    · exact hK.disj x h1 h3
  · intro x hx
    exact hdg x (hmemE x hx)
  · intro x hx
    exact hK.diagI x ((hme x).1 hx).1
  · intro i j h hij
    obtain ⟨h1, h2⟩ := (hme _).1 h
    refine (hme _).2 ⟨hK.innerL i j h1 hij, fun h3 => hr ?_⟩
    rw [← h3]; exact h1
  · intro i j h
    obtain ⟨h1, h2⟩ := (hme _).1 h
    refine (hme _).2 ⟨hK.innerU i j h1, fun h3 => hd ?_⟩
    rw [← h3]; exact h1
  · intro i j h hij
    obtain ⟨h1, h2⟩ := (hU' _).1 h
    refine (hU' _).2 ⟨hK.outerL i j h1 hij, fun h3 => ?_⟩
    -- the right neighbour of the final hole is not in `D`, so it lies in `inner`
    rcases h1 with h4 | h4
    · have h5 := hK.innerL i j h4 hij
      have h6 := hce_in (h3 ▸ h5)
      apply hr
      rw [← h6, ← h3]
      exact h4
    · apply hce1
      rw [← h3]
      exact Or.inr h4
  · intro i j h
    obtain ⟨h1, h2⟩ := (hU' _).1 h
    refine (hU' _).2 ⟨hK.outerU i j h1, fun h3 => ?_⟩
    rcases h1 with h4 | h4
    · have h5 := hK.innerU i j h4
      have h6 := hce_in (h3 ▸ h5)
      apply hd
      rw [← h6, ← h3]
      exact h4
    · apply hce2
      rw [← h3]
      exact Or.inr h4

theorem rectify_succ_rs (f : ℕ) (L : LTab) (inner : List (ℕ × ℕ)) :
    rectify (f + 1) L inner =
      match inner.find? (fun x => !(inner.contains (x.1, x.2 + 1)) &&
          !(inner.contains (x.1 + 1, x.2))) with
      | none => L
      | some c => rectify f (slide (2 * L.length + 2 * inner.length + 2) L c) (inner.erase c) := by
  rw [rectify]
  rfl

/-- **Restriction commutes with rectification** (the note's own step in Lemma (lem:hook)):
  the entries with labels `≤ m` of the rectification form the rectification of the entries with
  labels `≤ m`, with the same slides. -/
theorem rectify_restrict_rs (m : ℕ) : ∀ (f : ℕ) (L : LTab) (inner : List (ℕ × ℕ)),
    RectInv_rs L inner →
    (rectify f L inner).filter (fun e => decide (e.2 ≤ m)) =
      rectify f (L.filter fun e => decide (e.2 ≤ m)) inner := by
  intro f
  induction f with
  | zero => intro L inner _; rw [rectify, rectify]
  | succ f ih =>
    intro L inner hK
    rw [rectify_succ_rs, rectify_succ_rs]
    cases hfind : inner.find? (fun x => !(inner.contains (x.1, x.2 + 1)) &&
        !(inner.contains (x.1 + 1, x.2))) with
    | none => rfl
    | some c =>
      dsimp only
      have hc := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hp
      rw [ih _ _ (rectInv_step_rs L inner hK c hc hp.1 hp.2 _ (by omega))]
      congr 1
      rw [slide_restrict_rs m _ L c ⟨hK.nd, hK.disj c hc,
        fun e he f hf _ _ h3 h4 h5 => hK.mono e he f hf h3 h4 h5⟩]
      have h1 := seLen_le_rs (L.filter fun e => decide (e.2 ≤ m)) c
      have h2 : (L.filter fun e => decide (e.2 ≤ m)).length ≤ L.length :=
        List.length_filter_le _ _
      exact slide_fuel_rs _ _ _ c (by omega) (by omega)

theorem slide_labels_rs : ∀ (f : ℕ) (L : LTab) (c : ℕ × ℕ), ∀ x ∈ slide f L c,
    x.2 ∈ L.map (·.2) := by
  intro f
  induction f with
  | zero => intro L c x hx; rw [slide] at hx; exact List.mem_map.2 ⟨x, hx, rfl⟩
  | succ f ih =>
    intro L c x hx
    rw [slide_succ_rs] at hx
    cases h : nxt_rs L c with
    | none => rw [h] at hx; exact List.mem_map.2 ⟨x, hx, rfl⟩
    | some e =>
      rw [h] at hx
      have hmem := lk_mem_rs L _ _ (nxt_spec_rs L c e h).1
      have h1 := ih _ _ x hx
      rw [List.map_cons, List.mem_cons] at h1
      rcases h1 with h1 | h1
      · rw [h1]; exact List.mem_map.2 ⟨_, hmem, rfl⟩
      · obtain ⟨y, hy, hy2⟩ := List.mem_map.1 h1
        exact List.mem_map.2 ⟨y, ((mem_erase_rs _ _ _).1 hy).1, hy2⟩

theorem rectify_labels_rs : ∀ (f : ℕ) (L : LTab) (inner : List (ℕ × ℕ)),
    ∀ x ∈ rectify f L inner, x.2 ∈ L.map (·.2) := by
  intro f
  induction f with
  | zero => intro L inner x hx; rw [rectify] at hx; exact List.mem_map.2 ⟨x, hx, rfl⟩
  | succ f ih =>
    intro L inner x hx
    rw [rectify_succ_rs] at hx
    cases hfind : inner.find? (fun x => !(inner.contains (x.1, x.2 + 1)) &&
        !(inner.contains (x.1 + 1, x.2))) with
    | none => rw [hfind] at hx; exact List.mem_map.2 ⟨x, hx, rfl⟩
    | some c =>
      rw [hfind] at hx
      obtain ⟨y, hy, hy2⟩ := List.mem_map.1 (ih _ _ x hx)
      rw [← hy2]
      exact slide_labels_rs _ L c y hy

/-- `(L, inner)` is a standard skew shifted tableau of shape `ν/κ`: `κ = inner` and
  `ν = inner ∪ cells(L)` are shifted diagrams (cells `(i, j)` with `i ≤ j`, closed under passing
  to the left and upper neighbour), the labels of `L` are `1, …, |L|`, and they increase along
  rows and columns. -/
structure IsStdSkew_rs (L : LTab) (inner : List (ℕ × ℕ)) : Prop where
  nd : (L.map (·.1)).Nodup
  ind : inner.Nodup
  disj : ∀ x ∈ inner, x ∉ L.map (·.1)
  diagL : ∀ x ∈ L.map (·.1), x.1 ≤ x.2
  diagI : ∀ x ∈ inner, x.1 ≤ x.2
  innerL : ∀ i j, (i, j + 1) ∈ inner → i ≤ j → (i, j) ∈ inner
  innerU : ∀ i j, (i + 1, j) ∈ inner → (i, j) ∈ inner
  outerL : ∀ i j, (i, j + 1) ∈ L.map (·.1) → i ≤ j → ((i, j) ∈ inner ∨ (i, j) ∈ L.map (·.1))
  outerU : ∀ i j, (i + 1, j) ∈ L.map (·.1) → ((i, j) ∈ inner ∨ (i, j) ∈ L.map (·.1))
  labels : (L.map (·.2)).Perm (List.range' 1 L.length)
  rowInc : ∀ i j a b, ((i, j), a) ∈ L → ((i, j + 1), b) ∈ L → a < b
  colInc : ∀ i j a b, ((i, j), a) ∈ L → ((i + 1, j), b) ∈ L → a < b

theorem stdSkew_col_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) :
    ∀ (d i j b : ℕ), ((i + d, j), b) ∈ L → (i, j) ∉ inner →
      ∃ a, ((i, j), a) ∈ L ∧ a ≤ b ∧ (0 < d → a < b) := by
  intro d
  induction d with
  | zero => intro i j b hb _; exact ⟨b, hb, le_refl _, fun h => absurd h (lt_irrefl _)⟩
  | succ d ih =>
    intro i j b hb hni
    have h1 : (i + 1, j) ∉ inner := fun h2 => hni (h.innerU i j h2)
    obtain ⟨a1, ha1, hle, _⟩ := ih (i + 1) j b
      (by rw [show i + 1 + d = i + (d + 1) by omega]; exact hb) h1
    rcases h.outerU i j (List.mem_map.2 ⟨_, ha1, rfl⟩) with h2 | h2
    · exact absurd h2 hni
    · obtain ⟨e, he, he1⟩ := List.mem_map.1 h2
      have he' : ((i, j), e.2) ∈ L := by rw [← he1]; exact he
      have := h.colInc i j e.2 a1 he' ha1
      exact ⟨e.2, he', by omega, fun _ => by omega⟩

theorem stdSkew_row_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) :
    ∀ (d i j b : ℕ), ((i, j + d), b) ∈ L → i ≤ j → (i, j) ∉ inner →
      ∃ a, ((i, j), a) ∈ L ∧ a ≤ b ∧ (0 < d → a < b) := by
  intro d
  induction d with
  | zero => intro i j b hb _ _; exact ⟨b, hb, le_refl _, fun h => absurd h (lt_irrefl _)⟩
  | succ d ih =>
    intro i j b hb hij hni
    have h1 : (i, j + 1) ∉ inner := fun h2 => hni (h.innerL i j h2 hij)
    obtain ⟨a1, ha1, hle, _⟩ := ih i (j + 1) b
      (by rw [show j + 1 + d = j + (d + 1) by omega]; exact hb) (by omega) h1
    rcases h.outerL i j (List.mem_map.2 ⟨_, ha1, rfl⟩) hij with h2 | h2
    · exact absurd h2 hni
    · obtain ⟨e, he, he1⟩ := List.mem_map.1 h2
      have he' : ((i, j), e.2) ∈ L := by rw [← he1]; exact he
      have := h.rowInc i j e.2 a1 he' ha1
      exact ⟨e.2, he', by omega, fun _ => by omega⟩

theorem stdSkew_mono_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) :
    Mono_rs L := by
  intro e he f hf h1 h2 hne
  have hee : ((e.1.1, e.1.2), e.2) ∈ L := he
  have hff : ((f.1.1, f.1.2), f.2) ∈ L := hf
  have hed : e.1.1 ≤ e.1.2 := h.diagL _ (List.mem_map.2 ⟨e, he, rfl⟩)
  have heni : (e.1.1, e.1.2) ∉ inner := fun h3 => h.disj _ h3 (List.mem_map.2 ⟨e, he, rfl⟩)
  have h3 : (e.1.1, f.1.2) ∉ inner := fun h4 => heni
    (left_iter_rs (· ∈ inner) h.innerL e.1.1 f.1.2 h4 (f.1.2 - e.1.2) e.1.2 (by omega) hed)
  obtain ⟨a, ha, hab, hab'⟩ := stdSkew_col_rs L inner h (f.1.1 - e.1.1) e.1.1 f.1.2 f.2
    (by rw [show e.1.1 + (f.1.1 - e.1.1) = f.1.1 by omega]; exact hff) h3
  obtain ⟨a2, ha2, hab2, hab2'⟩ := stdSkew_row_rs L inner h (f.1.2 - e.1.2) e.1.1 e.1.2 a
    (by rw [show e.1.2 + (f.1.2 - e.1.2) = f.1.2 by omega]; exact ha) hed heni
  have h4 : a2 = e.2 := lab_unique_rs L h.nd _ _ _ ha2 hee
  have hlt : e.1.1 < f.1.1 ∨ e.1.2 < f.1.2 := by
    by_contra hc
    exact hne (Prod.ext (by omega) (by omega))
  rcases hlt with h5 | h5
  · have := hab' (by omega); omega
  · have := hab2' (by omega); omega

theorem stdSkew_rectInv_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) :
    RectInv_rs L inner := by
  refine ⟨h.nd, h.ind, h.disj, h.diagL, h.diagI, stdSkew_mono_rs L inner h, ?_, h.innerL,
    h.innerU, ?_, ?_⟩
  · intro e he f hf hef
    have hnd : (L.map (·.2)).Nodup := h.labels.nodup_iff.2 (List.nodup_range' ..)
    exact List.inj_on_of_nodup_map hnd he hf hef
  · rintro i j (h1 | h1) hij
    · exact Or.inl (h.innerL i j h1 hij)
    · exact h.outerL i j h1 hij
  · rintro i j (h1 | h1)
    · exact Or.inl (h.innerU i j h1)
    · exact h.outerU i j h1

theorem range'_filter_le_rs (N m : ℕ) :
    (List.range' 1 N).filter (fun x => decide (x ≤ m)) = List.range' 1 (min m N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range'_1_concat, List.filter_append, ih]
    by_cases h : 1 + N ≤ m
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_nil,
        show min m (N + 1) = N + 1 by omega, show min m N = N by omega, List.range'_1_concat]
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.append_nil]
      congr 1; omega

/-- The entries with labels `≤ m` of a standard skew shifted tableau form a standard skew
  shifted tableau with the same inner shape. -/
theorem stdSkew_filter_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) (m : ℕ) :
    IsStdSkew_rs (L.filter fun e => decide (e.2 ≤ m)) inner := by
  have hsub : ∀ e, e ∈ L.filter (fun e => decide (e.2 ≤ m)) ↔ e ∈ L ∧ e.2 ≤ m := by
    intro e; simp [List.mem_filter]
  have hcell : ∀ x, x ∈ (L.filter fun e => decide (e.2 ≤ m)).map (·.1) → x ∈ L.map (·.1) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨e, ((hsub e).1 he).1, rfl⟩
  refine ⟨h.nd.sublist (List.filter_sublist.map _), h.ind,
    fun x hx hx2 => h.disj x hx (hcell x hx2), fun x hx => h.diagL x (hcell x hx), h.diagI,
    h.innerL, h.innerU, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hx hij
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hx
    obtain ⟨heL, hem⟩ := (hsub e).1 he
    rcases h.outerL i j (List.mem_map.2 ⟨e, heL, he1⟩) hij with h1 | h1
    · exact Or.inl h1
    · obtain ⟨g, hg, hg1⟩ := List.mem_map.1 h1
      have hg' : ((i, j), g.2) ∈ L := by rw [← hg1]; exact hg
      have he' : ((i, j + 1), e.2) ∈ L := by rw [← he1]; exact heL
      have := h.rowInc i j g.2 e.2 hg' he'
      exact Or.inr (List.mem_map.2 ⟨g, (hsub g).2 ⟨hg, by omega⟩, hg1⟩)
  · intro i j hx
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hx
    obtain ⟨heL, hem⟩ := (hsub e).1 he
    rcases h.outerU i j (List.mem_map.2 ⟨e, heL, he1⟩) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨g, hg, hg1⟩ := List.mem_map.1 h1
      have hg' : ((i, j), g.2) ∈ L := by rw [← hg1]; exact hg
      have he' : ((i + 1, j), e.2) ∈ L := by rw [← he1]; exact heL
      have := h.colInc i j g.2 e.2 hg' he'
      exact Or.inr (List.mem_map.2 ⟨g, (hsub g).2 ⟨hg, by omega⟩, hg1⟩)
  · have h1 : ((L.filter fun e => decide (e.2 ≤ m)).map (·.2)) =
        (L.map (·.2)).filter (fun x => decide (x ≤ m)) := by
      rw [List.filter_map]; rfl
    have h2 : ((L.map (·.2)).filter (fun x => decide (x ≤ m))).Perm
        (List.range' 1 (min m L.length)) := by
      rw [← range'_filter_le_rs]; exact h.labels.filter _
    have h3 : (L.filter fun e => decide (e.2 ≤ m)).length = min m L.length := by
      have := h2.length_eq
      rw [← h1] at this
      simpa using this
    rw [h3, h1]; exact h2
  · intro i j a b ha hb
    exact h.rowInc i j a b ((hsub _).1 ha).1 ((hsub _).1 hb).1
  · intro i j a b ha hb
    exact h.colInc i j a b ((hsub _).1 ha).1 ((hsub _).1 hb).1

/-- **Restriction commutes with rectification**, for a standard skew shifted tableau. -/
theorem rect_restrict_rs (L : LTab) (inner : List (ℕ × ℕ)) (h : IsStdSkew_rs L inner) (m : ℕ) :
    (rectify (inner.length + 1) L inner).filter (fun e => decide (e.2 ≤ m)) =
      rectify (inner.length + 1) (L.filter fun e => decide (e.2 ≤ m)) inner :=
  rectify_restrict_rs m _ L inner (stdSkew_rectInv_rs L inner h)

/-- The inverse of the reading word of a standard labelled tableau: the reading positions
  (`+1`) of the cells in the order of their labels `1, 2, …`. -/
def invRead_rs (L : LTab) : List ℕ :=
  (List.range L.length).map fun l =>
    match L.find? (fun e => e.2 == l + 1) with
    | some e => readPos (L.map (·.1)) e.1 + 1
    | none => 0

theorem rowsOf_row_count_rs {α : Type*} (M : List ((ℕ × ℕ) × α)) (N i : ℕ) (hi : i < N)
    (p : α → Bool) :
    (((rowsOf M N).getD i []).filter p).length =
      (M.filter fun e => decide (e.1.1 = i) && p e.2).length := by
  unfold rowsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [← List.countP_eq_length_filter, List.countP_map, (List.mergeSort_perm _ _).countP_eq,
    List.countP_filter, ← List.countP_eq_length_filter]
  congr 1
  funext e
  simp [Bool.and_comm]

/-- **Cited: Worley, *A theory of shifted Young tableaux*, Ph.D. thesis, MIT, 1984; Sagan,
  *Shifted tableaux, Schur Q-functions, and a conjecture of R. Stanley*, JCTA 45 (1987)** (see
  Choi–Nam–Oh, *Shifted tableau switchings and shifted Littlewood–Richardson coefficients*,
  Prop. 2.4), **with Haiman, *On mixed insertion, symmetry, and shifted Young tableaux*,
  JCTA 50 (1989), Cor. 6.3, Thm. 6.10 and Cor. 5.5.** Let `L` be a standard skew shifted
  tableau with inner shape `inner` and reading word `v` (rows from bottom to top, each from left
  to right). Its shifted jeu de taquin rectification is the Worley–Sagan insertion tableau of
  `v` (Worley; Sagan; Haiman, Cor. 6.3), independently of the order of the slides (Haiman,
  Cor. 5.5), and the Worley–Sagan insertion tableau of `v` has the shape of `Q_mix(v⁻¹)`
  (Haiman, Thm. 6.10), which is the shape of `P_mix(v⁻¹)`. Hence row `i` of the rectification
  is as long as row `i` of `P_mix(v⁻¹)`. Checked by `#eval` (all rows) on the 236 standard
  fillings of the skew shifted shapes `ν/κ` with `ν ⊆ (4,3,2,1)`, `|ν/κ| ≤ 6`, and on the
  tableaux `Y` of Lemma (lem:hook) for the 864 + 4324 pairs `(S, k)` with `|μ| ≤ 7`,
  `n ∈ {3, 4}`. -/
theorem sagan_worley_rect_shape_cited (L : LTab) (inner : List (ℕ × ℕ))
    (h : IsStdSkew_rs L inner) (i : ℕ) :
    ((rectify (inner.length + 1) L inner).filter fun e => decide (e.1.1 = i)).length =
      ((Pmix (invRead_rs L)).getD i []).length := by
  sorry

/-! #### The internals of `shiftedEvac` -/

/-- The reflected tableau `T*` in the definition of `shiftedEvac`. -/
def starE_rs (n : ℕ) (T : STab) : List ((ℕ × ℕ) × ML) :=
  (cellsOf T).map fun e =>
    (((T.getD 0 []).length - 1 - e.1.2, (T.getD 0 []).length - 1 - e.1.1), (n + 1 - e.2.1, !e.2.2))

/-- The inner cells in the definition of `shiftedEvac`. -/
def innerE_rs (n : ℕ) (T : STab) : List (ℕ × ℕ) :=
  (List.range (T.getD 0 []).length).flatMap fun a =>
    (List.range (T.getD 0 []).length).filterMap fun b =>
      if a ≤ b ∧ ((starE_rs n T).find? fun e => e.1 == (a, b)).isNone then some (a, b) else none

/-- The letter of a label in the definition of `shiftedEvac`. -/
def letterE_rs (n : ℕ) (T : STab) (l : ℕ) : ℕ :=
  match ((stdMarked (starE_rs n T)).zip (starE_rs n T)).find? (fun p => p.1.2 == l) with
  | some p => p.2.2.1
  | none => 0

/-- The rectification `rect(st(T*))` in the definition of `shiftedEvac`. -/
def rectE_rs (n : ℕ) (T : STab) : LTab :=
  rectify ((innerE_rs n T).length + 1) (stdMarked (starE_rs n T)) (innerE_rs n T)

theorem shiftedEvac_eq_rs (n : ℕ) (T : STab) :
    shiftedEvac n T = rowsOf ((rectE_rs n T).map fun e =>
      (e.1, (letterE_rs n T e.2, decide (e.2 <
        (((rectE_rs n T).filter fun f => letterE_rs n T f.2 == letterE_rs n T e.2).foldl
          (fun acc f => if readPos ((rectE_rs n T).map (·.1)) f.1 <
            readPos ((rectE_rs n T).map (·.1)) acc.1 then f else acc) e).2)))) T.length := rfl

theorem evac_row0_rs (n k : ℕ) (T : STab) (hT : 0 < T.length) :
    (((shiftedEvac n T).getD 0 []).filter fun e => decide (e.1 ≤ k)).length =
      ((rectE_rs n T).filter fun e =>
        decide (e.1.1 = 0) && decide (letterE_rs n T e.2 ≤ k)).length := by
  rw [shiftedEvac_eq_rs, rowsOf_row_count_rs _ _ 0 hT, List.filter_map, List.length_map]
  rfl

theorem zip_map_self_rs {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).zip l = l.map fun x => (f x, x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem find_congr_rs {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem letterE_spec_rs (n : ℕ) (T : STab) (l : ℕ)
    (hl : l ∈ (stdMarked (starE_rs n T)).map (·.2)) :
    ∃ s ∈ starE_rs n T, l = 1 + StdEv.rkS_ev (starE_rs n T) s ∧ letterE_rs n T l = s.2.1 := by
  unfold letterE_rs
  rw [StdEv.stdMarked_eq_ev] at hl ⊢
  rw [zip_map_self_rs, List.find?_map]
  obtain ⟨e, he, hel⟩ := List.mem_map.1 hl
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 he
  generalize hfind : List.find? _ (starE_rs n T) = o
  cases o with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simpa using hel) (hfind s0 hs0)
  | some s =>
    have hs := List.mem_of_find?_eq_some hfind
    have hq := List.find?_some hfind
    simp only [Function.comp, beq_iff_eq] at hq
    exact ⟨s, hs, hq.symm, rfl⟩

theorem mem_innerE_rs (n : ℕ) (T : STab) (x : ℕ × ℕ) :
    x ∈ innerE_rs n T ↔
      x.1 ≤ x.2 ∧ x.2 < (T.getD 0 []).length ∧ x ∉ (starE_rs n T).map (·.1) := by
  unfold innerE_rs
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      refine ⟨h1.1, hb, ?_⟩
      have h2 := h1.2
      rw [Option.isNone_iff_eq_none, List.find?_eq_none] at h2
      intro hx
      obtain ⟨e, he, he1⟩ := List.mem_map.1 hx
      exact h2 e he (by simp [he1])
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.1, by omega, x.2, h2, ?_⟩
    rw [if_pos]
    refine ⟨h1, ?_⟩
    rw [Option.isNone_iff_eq_none, List.find?_eq_none]
    intro e he h4
    exact h3 (List.mem_map.2 ⟨e, he, by simpa using h4⟩)

theorem nodup_innerE_rs (n : ℕ) (T : STab) : (innerE_rs n T).Nodup := by
  unfold innerE_rs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · apply List.Nodup.filterMap _ List.nodup_range
    intro b b' x hb hb'
    split_ifs at hb hb' <;> simp at hb hb'
    rw [← hb] at hb'
    exact ((Prod.mk.inj hb').2).symm
  · apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b)
    · intro a b _ _ hab x hxa hxb
      simp only [List.mem_filterMap] at hxa hxb
      obtain ⟨_, _, h1⟩ := hxa
      obtain ⟨_, _, h2⟩ := hxb
      split_ifs at h1 h2 <;> simp at h1 h2
      rw [← h1] at h2
      exact hab ((Prod.mk.inj h2).1).symm
    · exact List.nodup_range

/-! #### The reflected tableau of an unprimed tableau -/

/-- The cells of an unprimed tableau `X`, with entries. -/
def baseE_rs (X : OTab) : List ((ℕ × ℕ) × ℕ) :=
  (List.range X.length).flatMap fun i => ((X.getD i []).zipIdx).map fun e => ((i, i + e.2), e.1)

/-- `μ_1`, the side of the staircase. -/
def mE_rs (X : OTab) : ℕ := (X.getD 0 []).length

/-- The reflected cell `u*`. -/
def scE_rs (m : ℕ) (c : (ℕ × ℕ) × ℕ) : ℕ × ℕ := (m - 1 - c.1.2, m - 1 - c.1.1)

/-- The reflected cell with its letter `(n + 1 - S(u))'`. -/
def psiE_rs (n m : ℕ) (c : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ML := (scE_rs m c, (n + 1 - c.2, true))

theorem hookCells_eq_rs (n k : ℕ) (X : OTab) :
    hookCells_ev n k X = (baseE_rs X).filter fun c => decide (n + 1 - c.2 ≤ k) := rfl

theorem mem_base_rs (X : OTab) (c : (ℕ × ℕ) × ℕ) :
    c ∈ baseE_rs X ↔ ∃ i t, i < X.length ∧ t < (X.getD i []).length ∧
      c = ((i, i + t), (X.getD i []).getD t 0) := by
  unfold baseE_rs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨i, hi, ⟨x, k⟩, hx, rfl⟩
    simp only at hx ⊢
    have hk : k < (X.getD i []).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    refine ⟨i, k, hi, hk, ?_⟩
    rw [List.getD_eq_getElem?_getD, hx]; rfl
  · rintro ⟨i, t, hi, ht, rfl⟩
    refine ⟨i, hi, ((X.getD i []).getD t 0, t), ?_, rfl⟩
    have ht' : t < (X[i]?.getD []).length := by simpa [List.getD_eq_getElem?_getD] using ht
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']

theorem unprimed_getD_rs (X : OTab) (i : ℕ) :
    (unprimedSTab X).getD i [] = (X.getD i []).map fun x => (x, false) := by
  simp only [unprimedSTab, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[i]? <;> simp

theorem cells_unprimed_rs (X : OTab) :
    cellsOf (unprimedSTab X) = (baseE_rs X).map fun c => (c.1, (c.2, false)) := by
  unfold cellsOf baseE_rs
  have hl : (unprimedSTab X).length = X.length := by simp [unprimedSTab]
  rw [List.map_flatMap, hl]
  congr 1
  funext i
  rw [unprimed_getD_rs, List.zipIdx_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  rfl

theorem star_eq_rs (n : ℕ) (X : OTab) :
    starE_rs n (unprimedSTab X) = (baseE_rs X).map (psiE_rs n (mE_rs X)) := by
  unfold starE_rs
  rw [cells_unprimed_rs, List.map_map, unprimed_getD_rs, List.length_map]
  rfl

theorem star_map_rs {β : Type*} (n : ℕ) (X : OTab) (F : (ℕ × ℕ) × ML → β) :
    (starE_rs n (unprimedSTab X)).map F = (baseE_rs X).map fun c => F (psiE_rs n (mE_rs X) c) := by
  rw [star_eq_rs, List.map_map]
  rfl

theorem star_filter_rs (n : ℕ) (X : OTab) (p : (ℕ × ℕ) × ML → Bool) :
    ((starE_rs n (unprimedSTab X)).filter p).length =
      ((baseE_rs X).filter fun c => p (psiE_rs n (mE_rs X) c)).length := by
  rw [star_eq_rs, List.filter_map, List.length_map]
  rfl

theorem mE_eq_rs (X : OTab) : ((unprimedSTab X).getD 0 []).length = mE_rs X := by
  rw [unprimed_getD_rs, List.length_map]
  rfl

theorem base_facts_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) :
    c.1.1 ≤ c.1.2 ∧ c.1.2 < mE_rs X ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  obtain ⟨i, t, hi, ht, rfl⟩ := (mem_base_rs X c).1 hc
  obtain ⟨hsh, hent, -, -⟩ := hX
  have hlen : ∀ a, (X.getD a []).length = μ.part a := by
    intro a; rw [← StdEv.shape_getD_gen_ev, hsh]; rfl
  have hL : X.length = μ.parts.length := by rw [← hsh]; simp [shapeOf]
  have hgap := part_gap μ (k := 0) (i := i) (by omega) (by omega)
  have := hent _ (getD_mem X [] i hi) _ (getD_mem _ 0 t ht)
  refine ⟨by simp, ?_, this.1, this.2⟩
  show i + t < mE_rs X
  unfold mE_rs
  rw [hlen 0]
  rw [hlen i] at ht
  omega

theorem base_inj_rs (X : OTab) (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X)
    (h : c.1 = d.1) : c = d := by
  obtain ⟨i, t, -, -, rfl⟩ := (mem_base_rs X c).1 hc
  obtain ⟨i', t', -, -, rfl⟩ := (mem_base_rs X d).1 hd
  simp only [Prod.mk.injEq] at h
  obtain rfl : i = i' := h.1
  obtain rfl : t = t' := by omega
  rfl

theorem nodup_base_rs (X : OTab) : (baseE_rs X).Nodup := by
  have := StdEv.nodup_cellsOf_ev (unprimedSTab X)
  rw [cells_unprimed_rs] at this
  exact List.Nodup.of_map _ this

/-- The cell above a cell of `X` is a cell of `X`, with a smaller entry. -/
theorem base_up_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) (i j x : ℕ)
    (h : ((i + 1, j), x) ∈ baseE_rs X) : ∃ y, ((i, j), y) ∈ baseE_rs X ∧ y < x := by
  obtain ⟨i', t, hi, ht, he⟩ := (mem_base_rs X _).1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  obtain ⟨hsh, hent, hrow, hcol⟩ := hX
  have hlen : ∀ a, (X.getD a []).length = μ.part a := by
    intro a; rw [← StdEv.shape_getD_gen_ev, hsh]; rfl
  have hL : X.length = μ.parts.length := by rw [← hsh]; simp [shapeOf]
  have hgap := part_gap μ (k := i) (i := i + 1) (by omega) (by omega)
  have ht' : t + 1 < (X.getD i []).length := by
    rw [hlen] at ht ⊢; omega
  refine ⟨(X.getD i []).getD (t + 1) 0, (mem_base_rs X _).2 ⟨i, t + 1, by omega, ht', ?_⟩,
    hcol i t ht' ht⟩
  simp only [Prod.mk.injEq, and_true, true_and]
  omega

/-- The cell to the left of a cell of `X` is a cell of `X`, with a weakly smaller entry. -/
theorem base_left_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) (i j x : ℕ)
    (h : ((i, j + 1), x) ∈ baseE_rs X) (hij : i ≤ j) : ∃ y, ((i, j), y) ∈ baseE_rs X ∧ y ≤ x := by
  obtain ⟨i', t, hi, ht, he⟩ := (mem_base_rs X _).1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨rfl, h2⟩, rfl⟩ := he
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨hsh, hent, hrow, hcol⟩ := hX
  refine ⟨(X.getD i []).getD t' 0, (mem_base_rs X _).2 ⟨i, t', hi, by omega, ?_⟩, hrow i t' ht⟩
  simp only [Prod.mk.injEq, and_true, true_and]
  omega

theorem sc_inj_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X)
    (h : scE_rs (mE_rs X) c = scE_rs (mE_rs X) d) : c = d := by
  have h1 := base_facts_rs n μ X hX c hc
  have h2 := base_facts_rs n μ X hX d hd
  apply base_inj_rs X c d hc hd
  simp only [scE_rs, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem mem_starcells_rs (n : ℕ) (X : OTab) (x : ℕ × ℕ) :
    x ∈ (starE_rs n (unprimedSTab X)).map (·.1) ↔ ∃ c ∈ baseE_rs X, scE_rs (mE_rs X) c = x := by
  rw [star_map_rs, List.mem_map]
  rfl

theorem star_pos_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    StdEv.PosC_ev (starE_rs n (unprimedSTab X)) := by
  intro e he
  rw [star_eq_rs] at he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  have := base_facts_rs n μ X hX c hc
  show 1 ≤ n + 1 - c.2
  omega

/-- `d` precedes `c` in the standardization of the reflected tableau: larger entry of `X`, or
  the same entry and later in the reading order of the reflected tableau. -/
def ordE_rs (n : ℕ) (X : OTab) (c d : (ℕ × ℕ) × ℕ) : Prop :=
  c.2 < d.2 ∨ (d.2 = c.2 ∧
    readPos ((starE_rs n (unprimedSTab X)).map (·.1)) (scE_rs (mE_rs X) c) <
      readPos ((starE_rs n (unprimedSTab X)).map (·.1)) (scE_rs (mE_rs X) d))

instance (n : ℕ) (X : OTab) (c d : (ℕ × ℕ) × ℕ) : Decidable (ordE_rs n X c d) := by
  unfold ordE_rs; infer_instance

theorem lt_iff_ord_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X) :
    StdEv.ltS_ev ((starE_rs n (unprimedSTab X)).map (·.1)) (psiE_rs n (mE_rs X) d)
      (psiE_rs n (mE_rs X) c) ↔ ordE_rs n X c d := by
  have h1 := base_facts_rs n μ X hX c hc
  have h2 := base_facts_rs n μ X hX d hd
  unfold StdEv.ltS_ev ordE_rs psiE_rs
  simp only [mcode, code, ↓reduceIte]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩

theorem rp_iff_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X) :
    readPos ((starE_rs n (unprimedSTab X)).map (·.1)) (scE_rs (mE_rs X) d) <
      readPos ((starE_rs n (unprimedSTab X)).map (·.1)) (scE_rs (mE_rs X) c) ↔
      (d.1.2 < c.1.2 ∨ (d.1.2 = c.1.2 ∧ c.1.1 < d.1.1)) := by
  have h1 := base_facts_rs n μ X hX c hc
  have h2 := base_facts_rs n μ X hX d hd
  have hdm : scE_rs (mE_rs X) d ∈ (starE_rs n (unprimedSTab X)).map (·.1) :=
    (mem_starcells_rs n X _).2 ⟨d, hd, rfl⟩
  have hcm : scE_rs (mE_rs X) c ∈ (starE_rs n (unprimedSTab X)).map (·.1) :=
    (mem_starcells_rs n X _).2 ⟨c, hc, rfl⟩
  constructor
  · intro h
    by_contra hh
    by_cases h3 : c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ d.1.1 < c.1.1)
    · have := readPos_lt_ev _ (scE_rs (mE_rs X) d) (scE_rs (mE_rs X) c) hcm
        (by simp only [scE_rs]; omega)
      omega
    · have h4 : scE_rs (mE_rs X) c = scE_rs (mE_rs X) d := by
        simp only [scE_rs, Prod.mk.injEq]; omega
      rw [h4] at h
      exact lt_irrefl _ h
  · intro h
    exact readPos_lt_ev _ (scE_rs (mE_rs X) c) (scE_rs (mE_rs X) d) hdm
      (by simp only [scE_rs]; omega)

theorem rk_eq_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) :
    StdEv.rkS_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) c) =
      ((baseE_rs X).filter fun d => decide (ordE_rs n X c d)).length := by
  unfold StdEv.rkS_ev
  rw [star_filter_rs]
  congr 1
  apply List.filter_congr
  intro d hd
  exact decide_eq_decide.2 (lt_iff_ord_rs n μ X hX c d hc hd)

theorem ord_total_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X) (hne : c ≠ d) :
    ordE_rs n X c d ∨ ordE_rs n X d c := by
  unfold ordE_rs
  rcases Nat.lt_trichotomy c.2 d.2 with h | h | h
  · exact Or.inl (Or.inl h)
  · have hcd : c.1 ≠ d.1 := fun h' => hne (base_inj_rs X c d hc hd h')
    have : (d.1.2 < c.1.2 ∨ (d.1.2 = c.1.2 ∧ c.1.1 < d.1.1)) ∨
        (c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ d.1.1 < c.1.1)) := by
      by_contra hh
      exact hcd (Prod.ext (by omega) (by omega))
    rcases this with h1 | h1
    · exact Or.inr (Or.inr ⟨h, (rp_iff_rs n μ X hX c d hc hd).2 h1⟩)
    · exact Or.inl (Or.inr ⟨h.symm, (rp_iff_rs n μ X hX d c hd hc).2 h1⟩)
  · exact Or.inr (Or.inl h)

theorem rk_lt_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) (hd : d ∈ baseE_rs X) (h : ordE_rs n X c d) :
    StdEv.rkS_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) d) <
      StdEv.rkS_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) c) := by
  have hpos := star_pos_rs n μ X hX
  have hdm : psiE_rs n (mE_rs X) d ∈ starE_rs n (unprimedSTab X) := by
    rw [star_eq_rs]; exact List.mem_map_of_mem hd
  have hcm : psiE_rs n (mE_rs X) c ∈ starE_rs n (unprimedSTab X) := by
    rw [star_eq_rs]; exact List.mem_map_of_mem hc
  exact StdEv.rk_lt_ev _ hpos _ _ hdm (hpos _ hcm) ((lt_iff_ord_rs n μ X hX c d hc hd).2 h)

/-- The labelled reflected cell of a cell of `X`. -/
def PsiE_rs (n : ℕ) (X : OTab) (c : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  (scE_rs (mE_rs X) c, 1 + StdEv.rkS_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) c))

theorem lab_eq_rs (n : ℕ) (X : OTab) :
    stdMarked (starE_rs n (unprimedSTab X)) = (baseE_rs X).map (PsiE_rs n X) := by
  rw [StdEv.stdMarked_eq_ev, star_map_rs]
  rfl

theorem lab_perm_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    ((stdMarked (starE_rs n (unprimedSTab X))).map (·.2)).Perm
      (List.range' 1 (stdMarked (starE_rs n (unprimedSTab X))).length) := by
  rw [lab_eq_rs, List.map_map, List.length_map]
  have hnd : ((baseE_rs X).map ((·.2) ∘ PsiE_rs n X)).Nodup := by
    apply List.Nodup.map_on _ (nodup_base_rs X)
    intro c hc d hd h
    by_contra hne
    simp only [Function.comp, PsiE_rs] at h
    rcases ord_total_rs n μ X hX c d hc hd hne with h1 | h1
    · have := rk_lt_rs n μ X hX c d hc hd h1; omega
    · have := rk_lt_rs n μ X hX d c hd hc h1; omega
  apply List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_range' ..)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_range'_1, Function.comp, PsiE_rs] at hx ⊢
    obtain ⟨c, hc, rfl⟩ := hx
    have := StdEv.rk_lt_len_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) c)
      (by rw [star_eq_rs]; exact List.mem_map_of_mem hc)
    have hl : (starE_rs n (unprimedSTab X)).length = (baseE_rs X).length := by
      rw [star_eq_rs, List.length_map]
    omega
  · rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (List.nodup_range' ..)]
    simp

/-- The label of `u*` is at most `|Y|` iff the letter of `u*` is at most `k`. -/
theorem label_le_iff_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c : (ℕ × ℕ) × ℕ) (hc : c ∈ baseE_rs X) :
    (PsiE_rs n X c).2 ≤ (hookCells_ev n k X).length ↔ n + 1 - c.2 ≤ k := by
  have hf := base_facts_rs n μ X hX c hc
  show 1 + StdEv.rkS_ev _ _ ≤ _ ↔ _
  rw [rk_eq_rs n μ X hX c hc, hookCells_eq_rs]
  constructor
  · intro h
    by_contra hk
    have := length_filter_mono_ev (baseE_rs X) (fun c => decide (n + 1 - c.2 ≤ k))
      (fun d => decide (ordE_rs n X c d)) (by
        intro d hd hq
        simp only [decide_eq_true_eq] at hq ⊢
        exact Or.inl (by omega))
    omega
  · intro h
    have := filter_len_lt_rs (baseE_rs X) (fun d => decide (ordE_rs n X c d))
      (fun c => decide (n + 1 - c.2 ≤ k)) c hc (by simpa using h) (by
        simp only [decide_eq_false_iff_not, ordE_rs]; omega) (by
        intro d hd hp
        simp only [decide_eq_true_eq, ordE_rs] at hp ⊢
        omega)
    omega

/-- The entries of `st(S*)` with labels `≤ |Y|` are the cells of `Y`. -/
theorem labm_eq_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    (stdMarked (starE_rs n (unprimedSTab X))).filter
        (fun e => decide (e.2 ≤ (hookCells_ev n k X).length)) =
      (hookCells_ev n k X).map (PsiE_rs n X) := by
  rw [lab_eq_rs, List.filter_map]
  congr 1
  show List.filter _ (baseE_rs X) = List.filter (fun c => decide (n + 1 - c.2 ≤ k)) (baseE_rs X)
  apply List.filter_congr
  intro c hc
  simp only [Function.comp]
  exact decide_eq_decide.2 (label_le_iff_rs n k μ X hX c hc)

theorem letter_le_iff_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (e : (ℕ × ℕ) × ℕ) (he : e ∈ rectE_rs n (unprimedSTab X)) :
    letterE_rs n (unprimedSTab X) e.2 ≤ k ↔ e.2 ≤ (hookCells_ev n k X).length := by
  have hl := rectify_labels_rs _ _ _ e he
  obtain ⟨s, hs, hls, hlet⟩ := letterE_spec_rs n _ e.2 hl
  rw [star_eq_rs] at hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  rw [hlet, hls]
  exact (label_le_iff_rs n k μ X hX c hc).symm

theorem rpY_lt_rs (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ cs)
    (h : c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ c.1.1 > d.1.1)) : rpY_ev cs c < rpY_ev cs d := by
  unfold rpY_ev
  apply length_filter_lt_ev _ _ _ _ c hc
  · simp
  · simp only [decide_eq_true_eq]; omega
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega

theorem rpY_lt_iff_rs (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ)
    (hd : d ∈ cs) (h : rpY_ev cs c < rpY_ev cs d) :
    c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ c.1.1 > d.1.1) := by
  by_contra hh
  rcases Nat.lt_trichotomy c.1.2 d.1.2 with h1 | h1 | h1
  · exact hh (Or.inl h1)
  · rcases Nat.lt_trichotomy c.1.1 d.1.1 with h2 | h2 | h2
    · have := rpY_lt_rs cs d c hd (Or.inr ⟨h1.symm, h2⟩); omega
    · have : rpY_ev cs c = rpY_ev cs d := by
        unfold rpY_ev; rw [h1, h2]
      omega
    · exact hh (Or.inr ⟨h1, h2⟩)
  · have := rpY_lt_rs cs d c hd (Or.inl h1); omega

theorem hook_filter_rs (n k : ℕ) (X : OTab) (P : (ℕ × ℕ) × ℕ → Bool) :
    ((hookCells_ev n k X).filter P).length =
      ((baseE_rs X).filter fun d => P d && decide (n + 1 - d.2 ≤ k)).length := by
  rw [hookCells_eq_rs, List.filter_filter]

/-- The label of `u*` in `st(S*)` is the label of `u*` in the standardization of `Y`. -/
theorem rk_labY_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c : (ℕ × ℕ) × ℕ) (hc : c ∈ hookCells_ev n k X) :
    StdEv.rkS_ev (starE_rs n (unprimedSTab X)) (psiE_rs n (mE_rs X) c) =
      labY_ev (hookCells_ev n k X) c := by
  have hc' := hc
  rw [hookCells_eq_rs, List.mem_filter] at hc'
  obtain ⟨hcb, hck⟩ := hc'
  simp only [decide_eq_true_eq] at hck
  rw [rk_eq_rs n μ X hX c hcb]
  unfold labY_ev
  rw [hook_filter_rs]
  congr 1
  apply List.filter_congr
  intro d hd
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hdk : n + 1 - d.2 ≤ k := by
      unfold ordE_rs at h; omega
    refine ⟨?_, hdk⟩
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, rpY_lt_rs _ c d hc ((rp_iff_rs n μ X hX d c hd hcb).1 h')⟩
  · rintro ⟨h, hdk⟩
    have hdc : d ∈ hookCells_ev n k X := by
      rw [hookCells_eq_rs, List.mem_filter]; exact ⟨hd, by simpa using hdk⟩
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, (rp_iff_rs n μ X hX d c hd hcb).2 (rpY_lt_iff_rs _ c d hdc h')⟩

/-- The reading position of `u*` in `Y`. -/
theorem rp_rpY_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (c : (ℕ × ℕ) × ℕ) (hc : c ∈ hookCells_ev n k X) :
    readPos ((hookCells_ev n k X).map (scE_rs (mE_rs X))) (scE_rs (mE_rs X) c) =
      rpY_ev (hookCells_ev n k X) c := by
  have hcb : c ∈ baseE_rs X := by
    rw [hookCells_eq_rs] at hc; exact (List.mem_filter.1 hc).1
  have h1 := base_facts_rs n μ X hX c hcb
  unfold readPos rpY_ev
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro d hd
  have hdb : d ∈ baseE_rs X := by
    rw [hookCells_eq_rs] at hd; exact (List.mem_filter.1 hd).1
  have h2 := base_facts_rs n μ X hX d hdb
  simp only [Function.comp, scE_rs]
  apply decide_eq_decide.2
  omega

/-- The inverse reading word of the standardization of `Y` is `v⁻¹`. -/
theorem invRead_eq_rs (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    invRead_rs ((hookCells_ev n k X).map (PsiE_rs n X)) = vinv_ev n k X := by
  unfold invRead_rs vinv_ev
  rw [List.length_map]
  apply List.map_congr_left
  intro l _
  rw [List.find?_map]
  have hfind : (hookCells_ev n k X).find? ((fun e : (ℕ × ℕ) × ℕ => e.2 == l + 1) ∘ PsiE_rs n X) =
      (hookCells_ev n k X).find? (fun c => labY_ev (hookCells_ev n k X) c == l) := by
    apply find_congr_rs
    intro c hc
    simp only [Function.comp, PsiE_rs]
    rw [rk_labY_rs n k μ X hX c hc, Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    omega
  rw [hfind]
  cases h : (hookCells_ev n k X).find? (fun c => labY_ev (hookCells_ev n k X) c == l) with
  | none => rfl
  | some c =>
    have hc := List.mem_of_find?_eq_some h
    simp only [Option.map_some]
    show readPos (((hookCells_ev n k X).map (PsiE_rs n X)).map (·.1)) (scE_rs (mE_rs X) c) + 1 =
      rpY_ev (hookCells_ev n k X) c + 1
    rw [List.map_map, ← rp_rpY_rs n k μ X hX c hc]
    rfl

/-- `st(S*)` is a standard skew shifted tableau of shape `δ_m / (δ_m ∖ μ*)`. -/
theorem evac_stdSkew_rs (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    IsStdSkew_rs (stdMarked (starE_rs n (unprimedSTab X))) (innerE_rs n (unprimedSTab X)) := by
  have hcells : (stdMarked (starE_rs n (unprimedSTab X))).map (·.1) =
      (baseE_rs X).map (scE_rs (mE_rs X)) := by
    rw [lab_eq_rs, List.map_map]; rfl
  have hmemc : ∀ x, x ∈ (stdMarked (starE_rs n (unprimedSTab X))).map (·.1) ↔
      ∃ c ∈ baseE_rs X, scE_rs (mE_rs X) c = x := by
    intro x; rw [hcells, List.mem_map]
  have hmemi : ∀ x, x ∈ innerE_rs n (unprimedSTab X) ↔
      x.1 ≤ x.2 ∧ x.2 < mE_rs X ∧ ¬ ∃ c ∈ baseE_rs X, scE_rs (mE_rs X) c = x := by
    intro x; rw [mem_innerE_rs, mE_eq_rs, mem_starcells_rs]
  have hmeml : ∀ e, e ∈ stdMarked (starE_rs n (unprimedSTab X)) ↔
      ∃ c ∈ baseE_rs X, PsiE_rs n X c = e := by
    intro e; rw [lab_eq_rs, List.mem_map]
  have hbf := base_facts_rs n μ X hX
  refine ⟨?_, nodup_innerE_rs _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lab_perm_rs n μ X hX, ?_, ?_⟩
  · rw [hcells]
    exact List.Nodup.map_on (fun c hc d hd h => sc_inj_rs n μ X hX c d hc hd h) (nodup_base_rs X)
  · intro x hx hx2
    exact ((hmemi x).1 hx).2.2 ((hmemc x).1 hx2)
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := (hmemc x).1 hx
    have := hbf c hc
    simp only [scE_rs]
    omega
  · intro x hx
    exact ((hmemi x).1 hx).1
  · intro i j h hij
    obtain ⟨h1, h2, h3⟩ := (hmemi _).1 h
    refine (hmemi _).2 ⟨hij, by simp only at h2 ⊢; omega, ?_⟩
    rintro ⟨c, hc, hsc⟩
    apply h3
    have hf := hbf c hc
    obtain ⟨⟨r, col⟩, x⟩ := c
    simp only [scE_rs, Prod.mk.injEq] at hsc
    simp only at hf h2
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨y, hy, -⟩ := base_up_rs n μ X hX r' col x hc
    exact ⟨_, hy, by simp only [scE_rs, Prod.mk.injEq]; omega⟩
  · intro i j h
    obtain ⟨h1, h2, h3⟩ := (hmemi _).1 h
    refine (hmemi _).2 ⟨by simp only at h1 ⊢; omega, h2, ?_⟩
    rintro ⟨c, hc, hsc⟩
    apply h3
    have hf := hbf c hc
    obtain ⟨⟨r, col⟩, x⟩ := c
    simp only [scE_rs, Prod.mk.injEq] at hsc
    simp only at hf h1 h2
    obtain ⟨col', rfl⟩ : ∃ col', col = col' + 1 := ⟨col - 1, by omega⟩
    obtain ⟨y, hy, -⟩ := base_left_rs n μ X hX r col' x hc (by omega)
    exact ⟨_, hy, by simp only [scE_rs, Prod.mk.injEq]; omega⟩
  · intro i j hx hij
    obtain ⟨c, hc, hsc⟩ := (hmemc _).1 hx
    have hf := hbf c hc
    by_cases h : ∃ c ∈ baseE_rs X, scE_rs (mE_rs X) c = (i, j)
    · exact Or.inr ((hmemc _).2 h)
    · refine Or.inl ((hmemi _).2 ⟨hij, ?_, h⟩)
      simp only [scE_rs, Prod.mk.injEq] at hsc
      simp only
      omega
  · intro i j hx
    obtain ⟨c, hc, hsc⟩ := (hmemc _).1 hx
    have hf := hbf c hc
    simp only [scE_rs, Prod.mk.injEq] at hsc
    by_cases h : ∃ c ∈ baseE_rs X, scE_rs (mE_rs X) c = (i, j)
    · exact Or.inr ((hmemc _).2 h)
    · refine Or.inl ((hmemi _).2 ⟨?_, ?_, h⟩)
      · simp only; omega
      · simp only; omega
  · intro i j a b ha hb
    obtain ⟨c, hc, hce⟩ := (hmeml _).1 ha
    obtain ⟨d, hd, hde⟩ := (hmeml _).1 hb
    have hfc := hbf c hc
    have hfd := hbf d hd
    have hlt : ordE_rs n X d c := by
      obtain ⟨⟨r, col⟩, x⟩ := c
      obtain ⟨⟨r2, col2⟩, y⟩ := d
      simp only [PsiE_rs, Prod.mk.injEq, scE_rs] at hce hde
      simp only at hfc hfd
      have h1 : col = col2 := by omega
      have h2 : r = r2 + 1 := by omega
      subst h1 h2
      obtain ⟨y', hy', hlt⟩ := base_up_rs n μ X hX r2 col x hc
      have h3 := base_inj_rs X _ _ hy' hd rfl
      have hyy : y' = y := (Prod.mk.inj h3).2
      exact Or.inl (by rw [← hyy]; exact hlt)
    have := rk_lt_rs n μ X hX d c hd hc hlt
    have ha' : a = (PsiE_rs n X c).2 := by rw [hce]
    have hb' : b = (PsiE_rs n X d).2 := by rw [hde]
    rw [ha', hb']
    show 1 + _ < 1 + _
    omega
  · intro i j a b ha hb
    obtain ⟨c, hc, hce⟩ := (hmeml _).1 ha
    obtain ⟨d, hd, hde⟩ := (hmeml _).1 hb
    have hfc := hbf c hc
    have hfd := hbf d hd
    have hlt : ordE_rs n X d c := by
      have hrp := rp_iff_rs n μ X hX c d hc hd
      obtain ⟨⟨r, col⟩, x⟩ := c
      obtain ⟨⟨r2, col2⟩, y⟩ := d
      simp only [PsiE_rs, Prod.mk.injEq, scE_rs] at hce hde
      simp only at hfc hfd hrp
      have h1 : col = col2 + 1 := by omega
      have h2 : r = r2 := by omega
      subst h1 h2
      obtain ⟨y', hy', hle⟩ := base_left_rs n μ X hX r col2 x hc (by omega)
      have h3 := base_inj_rs X _ _ hy' hd rfl
      have hyy : y' = y := (Prod.mk.inj h3).2
      rw [hyy] at hle
      by_cases hxy : y < x
      · exact Or.inl hxy
      · exact Or.inr ⟨by simp only; omega, hrp.2 (Or.inl (by omega))⟩
    have := rk_lt_rs n μ X hX d c hd hc hlt
    have ha' : a = (PsiE_rs n X c).2 := by rw [hce]
    have hb' : b = (PsiE_rs n X d).2 := by rw [hde]
    rw [ha', hb']
    show 1 + _ < 1 + _
    omega

/-- **Lemma (lem:hook), "Reduction to a hook statistic".** The entries `≤ k` of `E(S)` form
  `rect(Y)`, whose first row is as long as that of `P_mix(v⁻¹)`. The note's own part is proved
  here: restriction to an initial segment of labels commutes with jeu de taquin slides
  (`rect_restrict_rs`), the cells of `st(S*)` with labels `≤ |Y|` form the standardization of
  `Y` (`labm_eq_rs`), which is a standard skew shifted tableau (`evac_stdSkew_rs`,
  `stdSkew_filter_rs`) with inverse reading word `v⁻¹` (`invRead_eq_rs`). The literature part
  is `sagan_worley_rect_shape_cited`. The split was checked by `#eval` on 864 + 4324 pairs
  `(S, k)`. -/
theorem rect_step_ev (n k : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X)
    (hk : 1 ≤ k ∧ k ≤ n) :
    (((shiftedEvac n (unprimedSTab X)).getD 0 []).filter fun e => decide (e.1 ≤ k)).length =
      ((Pmix (vinv_ev n k X)).getD 0 []).length := by
  by_cases hX0 : X = []
  · subst hX0; rfl
  have hT : 0 < (unprimedSTab X).length := by
    have := List.length_pos_iff.2 hX0
    simpa [unprimedSTab] using this
  have hstd := evac_stdSkew_rs n μ X hX
  rw [evac_row0_rs n k _ hT]
  have h1 : (rectE_rs n (unprimedSTab X)).filter (fun e =>
        decide (e.1.1 = 0) && decide (letterE_rs n (unprimedSTab X) e.2 ≤ k)) =
      ((rectE_rs n (unprimedSTab X)).filter
        (fun e => decide (e.2 ≤ (hookCells_ev n k X).length))).filter
          (fun e => decide (e.1.1 = 0)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e he
    rw [decide_eq_decide.2 (letter_le_iff_rs n k μ X hX e he)]
  rw [h1]
  unfold rectE_rs
  rw [rect_restrict_rs _ _ hstd, labm_eq_rs n k μ X hX, ← invRead_eq_rs n k μ X hX]
  exact sagan_worley_rect_shape_cited _ _
    (by rw [← labm_eq_rs n k μ X hX]; exact stdSkew_filter_rs _ _ hstd _) 0

/-! #### Ranks in the two orders -/

theorem rp_lt_ev (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ cs)
    (h : c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ c.1.1 > d.1.1)) : rpY_ev cs c < rpY_ev cs d := by
  unfold rpY_ev
  apply length_filter_lt_ev _ _ _ _ c hc
  · simp
  · simp only [decide_eq_true_eq]; omega
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega

theorem rp_lt_len_ev (cs : List ((ℕ × ℕ) × ℕ)) (c : (ℕ × ℕ) × ℕ) (hc : c ∈ cs) :
    rpY_ev cs c < cs.length := by
  unfold rpY_ev
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨c, hc, by simp⟩

theorem lab_lt_ev (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ) (hc : c ∈ cs)
    (h : c.2 > d.2 ∨ (c.2 = d.2 ∧ rpY_ev cs c > rpY_ev cs d)) : labY_ev cs c < labY_ev cs d := by
  unfold labY_ev
  apply length_filter_lt_ev _ _ _ _ c hc
  · simp
  · simp only [decide_eq_true_eq]; omega
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega

theorem lab_lt_len_ev (cs : List ((ℕ × ℕ) × ℕ)) (c : (ℕ × ℕ) × ℕ) (hc : c ∈ cs) :
    labY_ev cs c < cs.length := by
  unfold labY_ev
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨c, hc, by simp⟩

/-- Cells are determined by their coordinates. -/
def CoordInj_ev (cs : List ((ℕ × ℕ) × ℕ)) : Prop := ∀ c ∈ cs, ∀ d ∈ cs, c.1 = d.1 → c = d

theorem rp_inj_ev (cs : List ((ℕ × ℕ) × ℕ)) (hcs : CoordInj_ev cs) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ cs) (hd : d ∈ cs) (h : rpY_ev cs c = rpY_ev cs d) : c = d := by
  apply hcs c hc d hd
  by_contra hne
  have hne' : c.1.1 ≠ d.1.1 ∨ c.1.2 ≠ d.1.2 := by
    by_contra hh
    push Not at hh
    exact hne (Prod.ext hh.1 hh.2)
  rcases Nat.lt_trichotomy c.1.2 d.1.2 with h1 | h1 | h1
  · have := rp_lt_ev cs c d hc (Or.inl h1); omega
  · rcases Nat.lt_trichotomy c.1.1 d.1.1 with h2 | h2 | h2
    · have := rp_lt_ev cs d c hd (Or.inr ⟨h1.symm, h2⟩); omega
    · omega
    · have := rp_lt_ev cs c d hc (Or.inr ⟨h1, h2⟩); omega
  · have := rp_lt_ev cs d c hd (Or.inl h1); omega

theorem rp_lt_iff_ev (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ cs) (hd : d ∈ cs) (h : rpY_ev cs c < rpY_ev cs d) :
    c.1.2 < d.1.2 ∨ (c.1.2 = d.1.2 ∧ c.1.1 > d.1.1) := by
  by_contra hh
  rcases Nat.lt_trichotomy c.1.2 d.1.2 with h1 | h1 | h1
  · exact hh (Or.inl h1)
  · rcases Nat.lt_trichotomy c.1.1 d.1.1 with h2 | h2 | h2
    · have := rp_lt_ev cs d c hd (Or.inr ⟨h1.symm, h2⟩); omega
    · have : rpY_ev cs c = rpY_ev cs d := by
        unfold rpY_ev; rw [h1, h2]
      omega
    · exact hh (Or.inr ⟨h1, h2⟩)
  · have := rp_lt_ev cs d c hd (Or.inl h1); omega

theorem lab_lt_iff_ev (cs : List ((ℕ × ℕ) × ℕ)) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ cs) (hd : d ∈ cs) (h : labY_ev cs c < labY_ev cs d) :
    c.2 > d.2 ∨ (c.2 = d.2 ∧ rpY_ev cs c > rpY_ev cs d) := by
  by_contra hh
  rcases Nat.lt_trichotomy c.2 d.2 with h1 | h1 | h1
  · have := lab_lt_ev cs d c hd (Or.inl h1); omega
  · rcases Nat.lt_trichotomy (rpY_ev cs c) (rpY_ev cs d) with h2 | h2 | h2
    · have := lab_lt_ev cs d c hd (Or.inr ⟨h1.symm, h2⟩); omega
    · have : labY_ev cs c = labY_ev cs d := by
        unfold labY_ev; rw [h1, h2]
      omega
    · exact hh (Or.inr ⟨h1, h2⟩)
  · exact hh (Or.inl h1)

theorem lab_inj_ev (cs : List ((ℕ × ℕ) × ℕ)) (hcs : CoordInj_ev cs) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ cs) (hd : d ∈ cs) (h : labY_ev cs c = labY_ev cs d) : c = d := by
  apply rp_inj_ev cs hcs c d hc hd
  by_contra hne
  rcases Nat.lt_trichotomy c.2 d.2 with h1 | h1 | h1
  · have := lab_lt_ev cs d c hd (Or.inl h1); omega
  · rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · have := lab_lt_ev cs d c hd (Or.inr ⟨h1.symm, h2⟩); omega
    · have := lab_lt_ev cs c d hc (Or.inr ⟨h1, h2⟩); omega
  · have := lab_lt_ev cs c d hc (Or.inl h1); omega

/-- Every label `l < L` is taken. -/
theorem lab_surj_ev (cs : List ((ℕ × ℕ) × ℕ)) (hcs : CoordInj_ev cs) (hnd : cs.Nodup) (l : ℕ)
    (hl : l < cs.length) : ∃ c ∈ cs, labY_ev cs c = l := by
  classical
  have himg : cs.toFinset.image (labY_ev cs) = Finset.range cs.length := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (lab_lt_len_ev cs c (List.mem_toFinset.mp hc))
    · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd, Finset.card_range]
      intro c hc d hd h
      exact lab_inj_ev cs hcs c d (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hd) h
  have : l ∈ cs.toFinset.image (labY_ev cs) := by rw [himg]; exact Finset.mem_range.mpr hl
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp this
  exact ⟨c, List.mem_toFinset.mp hc, rfl⟩

/-! #### The cells of `Y` for an array -/

theorem mem_hookCells_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (n k : ℕ) (c : (ℕ × ℕ) × ℕ) :
    c ∈ hookCells_ev n k (arrayRows F) ↔
      ∃ v : Cell μ.parts.length (fun i => μ.parts.get i),
        c = ((v.1.val, v.1.val + v.2.val), v.1.val + 1 + (F v).val) ∧ n + 1 - c.2 ≤ k := by
  have hlen : (arrayRows F).length = μ.parts.length := by simp [arrayRows]
  unfold hookCells_ev
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_zipIdx_iff_getElem?, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, ⟨x, t⟩, hx, rfl⟩, hk⟩
    have hi' : i < μ.parts.length := by omega
    rw [arrayRows_row F i hi'] at hx
    simp only at hx
    have ht : t < μ.parts.get ⟨i, hi'⟩ := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; exact Nat.le_of_not_lt hc)] at hx
      simp at hx
    rw [List.getElem?_eq_getElem (by simpa using ht)] at hx
    simp only [List.getElem_ofFn, Option.some.injEq] at hx
    exact ⟨⟨⟨i, hi'⟩, ⟨t, ht⟩⟩, by simp [← hx], hk⟩
  · rintro ⟨v, rfl, hk⟩
    refine ⟨⟨v.1.val, by rw [hlen]; exact v.1.isLt, (v.1.val + 1 + (F v).val, v.2.val), ?_, rfl⟩, hk⟩
    rw [arrayRows_row F _ v.1.isLt]
    simp only
    rw [List.getElem?_eq_getElem (by simp)]
    simp

theorem coordInj_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (n k : ℕ) :
    CoordInj_ev (hookCells_ev n k (arrayRows F)) := by
  intro c hc d hd h
  obtain ⟨v, rfl, -⟩ := (mem_hookCells_ev F n k c).mp hc
  obtain ⟨w, rfl, -⟩ := (mem_hookCells_ev F n k d).mp hd
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := v
  obtain ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩ := w
  simp only [Prod.mk.injEq] at h
  obtain rfl : i = i' := h.1
  obtain rfl : t = t' := by omega
  rfl

theorem nodup_hookCells_ev (n k : ℕ) (S : OTab) : (hookCells_ev n k S).Nodup := by
  unfold hookCells_ev
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · apply List.Nodup.map
    · intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2 (by omega)
    · apply List.Nodup.of_map Prod.snd
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' ..
  · apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b)
    · intro a b _ _ hab x hxa hxb
      simp only [List.mem_map] at hxa hxb
      obtain ⟨e, -, rfl⟩ := hxa
      obtain ⟨e', -, he⟩ := hxb
      simp only [Prod.mk.injEq] at he
      exact hab he.1.1.symm
    · exact List.nodup_range

theorem cs_facts_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (n k : ℕ) (c : (ℕ × ℕ) × ℕ)
    (hc : c ∈ hookCells_ev n k (arrayRows F)) :
    c.1.1 ≤ c.1.2 ∧ 1 ≤ c.2 ∧ c.2 ≤ la.len ∧ n + 1 - c.2 ≤ k ∧
      c.1.2 - c.1.1 < la.part (c.2 - 1) := by
  obtain ⟨v, rfl, hk⟩ := (mem_hookCells_ev F n k c).mp hc
  have := hF.fits v
  simp only at hk ⊢
  refine ⟨by omega, by omega, by omega, hk, ?_⟩
  rw [show v.1.val + v.2.val - v.1.val = v.2.val by omega,
    show v.1.val + 1 + (F v).val - 1 = v.1.val + (F v).val by omega]
  exact this.2

/-- Down a column of `S` the entries strictly increase. -/
theorem cs_col_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (n k : ℕ) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ hookCells_ev n k (arrayRows F)) (hd : d ∈ hookCells_ev n k (arrayRows F))
    (hcol : c.1.2 = d.1.2) (hrow : c.1.1 < d.1.1) : c.2 < d.2 := by
  obtain ⟨v, rfl, -⟩ := (mem_hookCells_ev F n k c).mp hc
  obtain ⟨w, rfl, -⟩ := (mem_hookCells_ev F n k d).mp hd
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := v
  obtain ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩ := w
  simp only at hcol hrow ⊢
  have := col_chain hF (i' - i) ⟨i, hi⟩ ⟨i', hi'⟩ t t' ht ht' (by simp; omega) (by simpa using hcol)
  omega

/-- The claim `g(u_{t+1}) ≥ g(u_t) + 1` of Lemma (lem:hook), with `g(u) = λ_{S(u)} - c(u)`:
  `d` lies in a column left of `c`, and `S(d) ≤ S(c)` if `d` is not above `c`. -/
theorem cs_g_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (n k : ℕ) (c d : (ℕ × ℕ) × ℕ)
    (hc : c ∈ hookCells_ev n k (arrayRows F)) (hd : d ∈ hookCells_ev n k (arrayRows F))
    (hcol : d.1.2 < c.1.2) (hs : c.1.1 ≤ d.1.1 → d.2 ≤ c.2) :
    la.part (c.2 - 1) + (d.1.2 - d.1.1) + 1 ≤ la.part (d.2 - 1) + (c.1.2 - c.1.1) := by
  obtain ⟨v, rfl, -⟩ := (mem_hookCells_ev F n k c).mp hc
  obtain ⟨w, rfl, -⟩ := (mem_hookCells_ev F n k d).mp hd
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := v
  obtain ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩ := w
  simp only at hcol hs ⊢
  have fv := hF.fits ⟨⟨i, hi⟩, ⟨t, ht⟩⟩
  have fw := hF.fits ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩
  simp only at fv fw
  rw [show i + t - i = t by omega, show i' + t' - i' = t' by omega]
  by_cases hii : i ≤ i'
  · have h1 := hs hii
    have := part_gap la (k := i' + 1 + (F ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩).val - 1)
      (i := i + 1 + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val - 1) (by omega) (by
        have : la.parts.length = la.len := rfl
        omega)
    omega
  · have hg := part_gap μ (k := i') (i := i) (by omega) hi
    rw [part_eq_get' μ i hi, part_eq_get' μ i' hi'] at hg
    have ht0 : t < μ.parts.get ⟨i, hi⟩ := ht
    have ht0' : t' < μ.parts.get ⟨i', hi'⟩ := ht'
    have hx : i + t - i' < μ.parts.get ⟨i', hi'⟩ := by omega
    have r := row_chain hF ⟨i', hi'⟩ (i + t - i' - t') t' ht' (by
      rw [show t' + (i + t - i' - t') = i + t - i' by omega]; exact hx)
    simp only [show t' + (i + t - i' - t') = i + t - i' by omega] at r
    have cc := col_chain hF (i - i') ⟨i', hi'⟩ ⟨i, hi⟩ (i + t - i') t hx ht (by simp; omega)
      (by simp; omega)
    have := part_gap la (k := i' + 1 + (F ⟨⟨i', hi'⟩, ⟨t', ht'⟩⟩).val - 1)
      (i := i + 1 + (F ⟨⟨i, hi⟩, ⟨t, ht⟩⟩).val - 1) (by omega) (by
        have : la.parts.length = la.len := rfl
        omega)
    omega

/-- The letter of `v⁻¹` at label `l`. -/
def phi_ev (cs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) : ℕ :=
  match cs.find? (fun c => labY_ev cs c == l) with
  | some c => rpY_ev cs c + 1
  | none => 0

theorem vinv_eq_ev (n k : ℕ) (S : OTab) :
    vinv_ev n k S =
      (List.range (hookCells_ev n k S).length).map (phi_ev (hookCells_ev n k S)) := rfl

/-- **Lemma (lem:hook)**, "Translation back to `S`" and the two parts: a hook subword of `v⁻¹`
  has length at most `λ_{n+1-k}`. -/
theorem bound_step_ev (la μ : SP) (h : μ.Subset la)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ la.len) (v : List ℕ)
    (hv : v.Sublist (vinv_ev la.len k (arrayRows F))) (hh : IsHookWord_eb v) :
    v.length ≤ la.part (la.len - k) := by
  have hB : IsBArray la μ F := by simpa [EB] using hF
  have hcs := coordInj_ev F la.len k
  have hnd := nodup_hookCells_ev la.len k (arrayRows F)
  rw [vinv_eq_ev] at hv
  obtain ⟨ls, hls, rfl⟩ := List.sublist_map_iff.mp hv
  have hsorted : ls.Pairwise (· < ·) := List.Pairwise.sublist hls List.pairwise_lt_range
  have hmem : ∀ l ∈ ls, l < (hookCells_ev la.len k (arrayRows F)).length :=
    fun l hl => List.mem_range.mp (hls.subset hl)
  -- the cell with a given label
  have key : ∀ i, i < ls.length → ∃ c, c ∈ hookCells_ev la.len k (arrayRows F) ∧
      labY_ev (hookCells_ev la.len k (arrayRows F)) c = ls.getD i 0 ∧
      (ls.map (phi_ev (hookCells_ev la.len k (arrayRows F)))).getD i 0 =
        rpY_ev (hookCells_ev la.len k (arrayRows F)) c + 1 := by
    intro i hi
    have e1 : (ls.map (phi_ev (hookCells_ev la.len k (arrayRows F)))).getD i 0 =
        phi_ev (hookCells_ev la.len k (arrayRows F)) ls[i] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    have e2 : ls.getD i 0 = ls[i] := List.getD_eq_getElem _ _ hi
    rw [e1, e2]
    obtain ⟨c0, hc0, hl0⟩ := lab_surj_ev _ hcs hnd ls[i] (hmem _ (List.getElem_mem hi))
    unfold phi_ev
    cases hf : (hookCells_ev la.len k (arrayRows F)).find?
        (fun c => labY_ev (hookCells_ev la.len k (arrayRows F)) c == ls[i]) with
    | none =>
      have := List.find?_eq_none.mp hf c0 hc0
      simp [hl0] at this
    | some c =>
      exact ⟨c, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩
  choose! D hD using key
  obtain ⟨a, hdec, hinc⟩ := hh
  simp only [List.length_map] at hdec hinc ⊢
  -- labels increase along the subword
  have hlab : ∀ i, i + 1 < ls.length →
      (D i).2 > (D (i + 1)).2 ∨ ((D i).2 = (D (i + 1)).2 ∧
        rpY_ev (hookCells_ev la.len k (arrayRows F)) (D i) >
          rpY_ev (hookCells_ev la.len k (arrayRows F)) (D (i + 1))) := by
    intro i hi
    apply lab_lt_iff_ev _ _ _ (hD i (by omega)).1 (hD (i + 1) hi).1
    rw [(hD i (by omega)).2.1, (hD (i + 1) hi).2.1, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ hi]
    exact List.pairwise_iff_getElem.mp hsorted i (i + 1) (by omega) hi (by omega)
  -- first part: g grows along the decreasing part
  have part1 : ∀ i, i ≤ a → i < ls.length →
      (D i).1.2 - (D i).1.1 + i + 1 ≤ la.part ((D i).2 - 1) := by
    intro i
    induction i with
    | zero =>
      intro _ h0
      have := (cs_facts_ev F hB la.len k (D 0) (hD 0 h0).1).2.2.2.2
      omega
    | succ i ih =>
      intro hia him
      have ih' := ih (by omega) (by omega)
      have hd := hdec i hia him
      rw [(hD i (by omega)).2.2, (hD (i + 1) him).2.2] at hd
      have hl := hlab i him
      rcases rp_lt_iff_ev _ _ _ (hD (i + 1) him).1 (hD i (by omega)).1 (by omega) with hc | hc
      · have := cs_g_ev F hB la.len k (D i) (D (i + 1)) (hD i (by omega)).1 (hD (i + 1) him).1 hc
          (fun _ => by omega)
        omega
      · have := cs_col_ev F hB la.len k (D i) (D (i + 1)) (hD i (by omega)).1 (hD (i + 1) him).1
          hc.1.symm hc.2
        omega
  -- second part: S strictly decreases along the increasing part
  have part2 : ∀ d i, a ≤ i → i + d < ls.length → (D (i + d)).2 + d ≤ (D i).2 := by
    intro d
    induction d with
    | zero => intro i _ _; exact le_refl _
    | succ d ih =>
      intro i hai hid
      have ih' := ih i hai (by omega)
      have hi := hinc (i + d) (by omega) (by omega)
      rw [(hD (i + d) (by omega)).2.2, (hD (i + d + 1) (by omega)).2.2] at hi
      have hl := hlab (i + d) (by omega)
      rw [show i + (d + 1) = i + d + 1 by omega]
      omega
  rcases Nat.eq_zero_or_pos ls.length with h0 | hpos
  · omega
  · -- the turning cell
    have hlast := (cs_facts_ev F hB la.len k (D (ls.length - 1)) (hD _ (by omega)).1)
    by_cases ha : a ≤ ls.length - 1
    · have p1 := part1 a (le_refl _) (by omega)
      have p2 := part2 (ls.length - 1 - a) a (le_refl _) (by omega)
      rw [show a + (ls.length - 1 - a) = ls.length - 1 by omega] at p2
      have fa := cs_facts_ev F hB la.len k (D a) (hD a (by omega)).1
      have := part_gap la (k := la.len - k) (i := (D a).2 - 1) (by omega) (by
        have : la.parts.length = la.len := rfl
        omega)
      omega
    · have p1 := part1 (ls.length - 1) (by omega) (by omega)
      have := part_gap la (k := la.len - k) (i := (D (ls.length - 1)).2 - 1) (by omega) (by
        have : la.parts.length = la.len := rfl
        omega)
      omega

end HookEv

/-- **Lemma (lem:hook).** The first row of `E(S)` has at most `λ_{n+1-k}` entries `≤ k`. -/
theorem lem_hook (la μ : SP) (h : μ.Subset la)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ la.len) :
    (((shiftedEvac la.len (unprimedSTab (arrayRows F))).getD 0 []).filter
      fun e => decide (e.1 ≤ k)).length ≤ la.part (la.len - k) := by
  have hB : IsBArray la μ F := by simpa [EB] using hF
  rw [HookEv.rect_step_ev la.len k μ _ (MixEv.arr_unprimedTab_ev F hB) hk]
  obtain ⟨v, hv1, hv2, hv3⟩ := (serrano_firstrow_hook_cited (HookEv.vinv_ev la.len k (arrayRows F))).1
  rw [← hv3]
  exact HookEv.bound_step_ev la μ h F hF k hk v hv1 hv2

/-! ### Helpers for `thm_evac` -/

namespace EvacEv

open CanonEv

variable {la μ : SP}

/-- The filling of the unprimed tableau `S = i + F` of an array. -/
def arrFill_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) : Filling la.len μ.parts.length (fun i => μ.parts.get i) :=
  fun u => (⟨u.1.val + (F u).val, (hF.fits u).1⟩, false)

theorem arr_rep_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) : Rep_ev (unprimedSTab (arrayRows F)) (arrFill_ev F hF) := by
  constructor
  · simp [shapeOf, unprimedSTab, arrayRows, List.map_ofFn, Function.comp_def]
  · intro u
    simp [unprimedSTab, arrayRows, List.getD_eq_getElem?_getD, Filling.absv, Filling.pr,
      arrFill_ev]
    omega

theorem arr_mstp_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) : IsMSTP (arrFill_ev F hF) := by
  constructor
  · intro i t h
    have := hF.row_mono i t h
    rw [Fin.le_iff_val_le_val] at this
    simp only [Filling.cd, Filling.absv, Filling.pr, arrFill_ev, code, Bool.false_eq_true,
      if_false]
    omega
  · intro i i' t t' ht ht' h1 h2
    have := hF.col_mono i i' t t' ht ht' h1 h2
    rw [Fin.le_iff_val_le_val] at this
    simp only [Filling.cd, Filling.absv, Filling.pr, arrFill_ev, code, Bool.false_eq_true,
      if_false]
    omega
  · intro i t t' ht ht' _ hp
    simp [Filling.pr, arrFill_ev] at hp
  · intro i i' t t' ht ht' hii h2 _ _
    have := col_chain hF (i'.val - i.val) i i' t t' ht ht' (by rw [Fin.lt_def] at hii; omega) h2
    rw [Fin.lt_def] at hii
    simp only [Filling.absv, arrFill_ev]
    omega
  · intro i h; rfl

theorem arr_inMSTP_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (hn : 0 < la.len) :
    InMSTP la.len μ.parts (unprimedSTab (arrayRows F)) ∧
      IsCanonical (unprimedSTab (arrayRows F)) := by
  have hR := arr_rep_ev F hF
  refine ⟨⟨hn, hR.shape, hR.range_ev, ?_⟩, (canon_iff_ev hR).mpr fun u _ => rfl⟩
  rw [hR.toFilling_eq_ev hn]
  simpa [SP.MSTPL, MSTP] using arr_mstp_ev F hF

theorem arr_inj_ev (F G : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : IsBArray la μ F) (hG : IsBArray la μ G)
    (h : unprimedSTab (arrayRows F) = unprimedSTab (arrayRows G)) : F = G := by
  have hR := arr_rep_ev G hG
  rw [← h] at hR
  have := (arr_rep_ev F hF).inj_ev hR
  funext u
  have hu := congrArg (fun T => (T u).1.val) this
  simp only [arrFill_ev] at hu
  exact Fin.ext (by omega)

theorem arr_nil_ev (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hμ : μ.parts.length = 0) : unprimedSTab (arrayRows F) = [] :=
  List.length_eq_zero_iff.mp (by simp [unprimedSTab, arrayRows, hμ])

theorem evac_nil_ev (n : ℕ) : shiftedEvac n [] = [] := by
  simp [shiftedEvac, rowsOf]

/-- The hook bound puts `E(S)` into `SOOT` (via `lem_firstrow`). -/
theorem evac_soot_ev (T : STab) (hT : InMSTP la.len μ.parts T)
    (hook : ∀ k, 1 ≤ k ∧ k ≤ la.len →
      ((T.getD 0 []).filter fun e => decide (e.1 ≤ k)).length ≤ la.part (la.len - k)) :
    InSOOT la μ.parts T := by
  obtain ⟨hn, hs, hr, hM⟩ := hT
  refine ⟨hs, hr, fun _ => ?_⟩
  by_cases hl : 0 < μ.parts.length
  · rw [lem_firstrow la μ.parts hl μ.strict]
    refine ⟨hM, fun j hj => ?_⟩
    have hR := rep_of_mstp_ev hn T hs hr
    have hM' : IsMSTP (toFilling la.len hn μ.parts T) := by simpa [SP.MSTPL, MSTP] using hM
    have hlt := (toFilling la.len hn μ.parts T ⟨⟨0, hl⟩, ⟨j, hj⟩⟩).1.isLt
    have hk := hook ((toFilling la.len hn μ.parts T).absv ⟨⟨0, hl⟩, ⟨j, hj⟩⟩)
      ⟨by simp [Filling.absv], by simp only [Filling.absv]; omega⟩
    have r1 := shape_rowlen_ev T μ.parts hs 0 hl
    have hall : ∀ x ∈ (T.getD 0 []).take (j + 1),
        decide (x.1 ≤ (toFilling la.len hn μ.parts T).absv ⟨⟨0, hl⟩, ⟨j, hj⟩⟩) = true := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_take] at ht
      rw [List.getElem_take]
      have htl : t < μ.parts.get ⟨0, hl⟩ := by omega
      have e := hR.ent ⟨⟨0, hl⟩, ⟨t, htl⟩⟩
      simp only at e
      rw [List.getD_eq_getElem _ _ (by omega)] at e
      rw [e]
      have := row_abs_mono_ev _ hM' ⟨0, hl⟩ (j - t) t htl (by
        rw [show t + (j - t) = j by omega]; exact hj)
      simp only [show t + (j - t) = j by omega] at this
      simpa using this
    have hsub := ((List.take_sublist (j + 1) (T.getD 0 [])).filter
      (fun e => decide (e.1 ≤ (toFilling la.len hn μ.parts T).absv ⟨⟨0, hl⟩, ⟨j, hj⟩⟩))).length_le
    rw [List.filter_eq_self.mpr hall, List.length_take] at hsub
    have hj' : j < (T.getD 0 []).length := by rw [r1]; exact hj
    have hpart : j < la.part
        (la.len - (toFilling la.len hn μ.parts T).absv ⟨⟨0, hl⟩, ⟨j, hj⟩⟩) := by omega
    have := (lt_f_iff la _ j).mpr ⟨by
      have : la.parts.length = la.len := rfl
      simp only [Filling.absv]; omega, hpart⟩
    omega
  · simp only [SP.SOOTL, SOOT, mem_filter]
    exact ⟨hM, fun u _ => absurd u.1.isLt (by omega)⟩

end EvacEv

/-- **Theorem (thm:evac).** (a) `E` maps `𝒮(λ/μ) ≅ E^B` injectively into canonical `SOOT`;
  (b) `T ∈ E(𝒮)` iff `T` is canonical and `E(T) ∈ 𝒮`; (c) `|E^D| ≤ |E^B| ≤ |SOOT^can| ≤ |SOOT|`
  and the formula for `|SOOT| - |E^B|`. -/
theorem thm_evac (la μ : SP) (h : μ.Subset la) :
    (∀ F ∈ EB la μ, InSOOT la μ.parts (shiftedEvac la.len (unprimedSTab (arrayRows F))) ∧
        IsCanonical (shiftedEvac la.len (unprimedSTab (arrayRows F)))) ∧
    Set.InjOn (fun (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) =>
      shiftedEvac la.len (unprimedSTab (arrayRows F))) ↑(EB la μ) ∧
    (∀ T, InSOOT la μ.parts T →
      ((∃ F ∈ EB la μ, shiftedEvac la.len (unprimedSTab (arrayRows F)) = T) ↔
        IsCanonical T ∧ ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T)) ∧
    (∃ C : Finset STab, (∀ T ∈ C, InSOOT la μ.parts T ∧ IsCanonical T) ∧
      (∀ T, InSOOT la μ.parts T → IsCanonical T → T ∈ C) ∧
      (ED la μ).card ≤ (EB la μ).card ∧ (EB la μ).card ≤ C.card ∧ C.card ≤ SP.sootCard la μ ∧
      (SP.sootCard la μ : ℤ) - (EB la μ).card =
        ∑ T ∈ C, ((2 : ℤ) ^ fOff T - 1) +
          (C.filter fun T => ¬ ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T).card) := by
  have hB : ∀ F ∈ EB la μ, IsBArray la μ F := fun F hF => by simpa [EB] using hF
  have core : ∀ F ∈ EB la μ,
      InSOOT la μ.parts (shiftedEvac la.len (unprimedSTab (arrayRows F))) ∧
      IsCanonical (shiftedEvac la.len (unprimedSTab (arrayRows F))) ∧
      shiftedEvac la.len (shiftedEvac la.len (unprimedSTab (arrayRows F))) =
        unprimedSTab (arrayRows F) := by
    intro F hF
    by_cases hn : 0 < la.len
    · obtain ⟨hM, hC⟩ := EvacEv.arr_inMSTP_ev F (hB F hF) hn
      have hev := lem_evacinv la.len μ _ hM hC
      exact ⟨EvacEv.evac_soot_ev _ hev.1 (fun k hk => lem_hook la μ h F hF k hk), hev.2.1,
        hev.2.2.2.2⟩
    · have hμ : μ.parts.length = 0 :=
          (by have := h.1; have hn2 := hn; unfold SP.len at this hn2; omega)
      rw [EvacEv.arr_nil_ev F hμ, EvacEv.evac_nil_ev, EvacEv.evac_nil_ev]
      refine ⟨⟨?_, by simp, fun hn' => absurd hn' hn⟩, ?_, rfl⟩
      · rw [List.length_eq_zero_iff.mp hμ]; rfl
      · intro e he; simp [cellsOf] at he
  have inj : Set.InjOn (fun (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) =>
      shiftedEvac la.len (unprimedSTab (arrayRows F))) ↑(EB la μ) := by
    intro F hF G hG hFG
    simp only at hFG
    apply EvacEv.arr_inj_ev F G (hB F hF) (hB G hG)
    calc unprimedSTab (arrayRows F)
        = shiftedEvac la.len (shiftedEvac la.len (unprimedSTab (arrayRows F))) :=
          (core F hF).2.2.symm
      _ = shiftedEvac la.len (shiftedEvac la.len (unprimedSTab (arrayRows G))) := by rw [hFG]
      _ = unprimedSTab (arrayRows G) := (core G hG).2.2
  have part3 : ∀ T, InSOOT la μ.parts T →
      ((∃ F ∈ EB la μ, shiftedEvac la.len (unprimedSTab (arrayRows F)) = T) ↔
        IsCanonical T ∧ ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T) := by
    intro T hT
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨(core F hF).2.1, F, hF, (core F hF).2.2.symm⟩
    · rintro ⟨hc, F, hF, hEq⟩
      refine ⟨F, hF, ?_⟩
      by_cases hn : 0 < la.len
      · have hM : InMSTP la.len μ.parts T :=
          ⟨hn, hT.1, hT.2.1, Finset.mem_of_mem_filter _ (hT.2.2 hn)⟩
        rw [hEq]
        exact (lem_evacinv la.len μ T hM hc).2.2.2.2
      · have hμ : μ.parts.length = 0 :=
          (by have := h.1; have hn2 := hn; unfold SP.len at this hn2; omega)
        have hT0 : T = [] := List.length_eq_zero_iff.mp (by
          have := congrArg List.length hT.1
          simpa [shapeOf, hμ] using this)
        subst hT0
        rw [EvacEv.arr_nil_ev F hμ, EvacEv.evac_nil_ev]
  refine ⟨fun F hF => ⟨(core F hF).1, (core F hF).2.1⟩, inj, part3, ?_⟩
  obtain ⟨C, hC1, hC2, hC3⟩ := (lem_canon la μ h).2.2.2.2.2
  refine ⟨C, hC1, hC2, ?_⟩
  have himg : (EB la μ).image (fun (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) =>
      shiftedEvac la.len (unprimedSTab (arrayRows F))) =
      C.filter fun T => ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T := by
    ext T
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨hC2 _ (core F hF).1 (core F hF).2.1, F, hF, (core F hF).2.2.symm⟩
    · rintro ⟨hTC, hP⟩
      exact ((part3 T (hC1 T hTC).1).mpr ⟨(hC1 T hTC).2, hP⟩)
  have hcard : (EB la μ).card =
      (C.filter fun T => ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T).card := by
    rw [← himg, card_image_of_injOn inj]
  have hsplit := Finset.card_filter_add_card_filter_not (s := C)
    (fun T => ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T)
  refine ⟨prop_EDEB la μ, by rw [hcard]; exact card_filter_le _ _, ?_, ?_⟩
  · rw [hC3, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun T _ => Nat.one_le_two_pow
  rw [hC3, Finset.sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  push_cast
  have h1 : ((EB la μ).card : ℤ) + ((C.filter fun T => ¬ ∃ F ∈ EB la μ,
      unprimedSTab (arrayRows F) = shiftedEvac la.len T).card : ℤ) = (C.card : ℤ) := by
    rw [hcard]; exact_mod_cast hsplit
  linarith

end ShiftedOOF
