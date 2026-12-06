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

/-- **Lemma (lem:Q).** For `w` of class `C_1(μ)`, `Q_mix(w) = U_μ`. Proof in the note uses
  Haiman [Thm 6.10, Cor 6.3, Rem 5.6, Cor 5.5] (cited). -/
theorem lem_Q (μ : SP) (w : List ℕ) (hw : w.Perm (List.range' 1 μ.size)) (hC : IsC1 μ.parts w) :
    Qmix w = superstandard μ.parts := by
  sorry

/-- **Lemma (lem:trunc).** (a) `P_mix(u)` has the letters of `u`; (b) `P_mix(u_{≤k})` is the
  subtableau of entries `≤ k`. -/
theorem lem_trunc (u : List ℕ) (k : ℕ) :
    (∀ x, wtL (absRows (Pmix u)) x = u.count x) ∧
      Pmix (u.filter fun x => decide (x ≤ k)) =
        ((Pmix u).map fun row => row.filter fun e => decide (e.1 ≤ k)).filter (· ≠ []) := by
  sorry

/-- **Theorem 23 (thm:EBSOOT)**, main part: `Φ(S)` has shape `μ`, lies in `SOOT(λ/μ)`, and `Φ`
  is injective on `E^B(λ/μ)`. -/
theorem thm_EBSOOT_phi (la μ : SP) (h : μ.Subset la) :
    (∀ F ∈ EB la μ, InSOOT la μ.parts (Phi F)) ∧ Set.InjOn (Phi (la := la) (μ := μ)) ↑(EB la μ) := by
  sorry

/-- **Theorem 23**, counting part `|E^D| ≤ |E^B| ≤ |SOOT|`. -/
theorem thm_EBSOOT (la μ : SP) (h : μ.Subset la) :
    (ED la μ).card ≤ (EB la μ).card ∧ (EB la μ).card ≤ SP.sootCard la μ := by
  sorry

/-! ## The cases of equality -/

open Classical in
/-- **Lemma (lem:weightclass).** `wt(Φ(S))_k = wt(S)_{n+1-k}`; hence a strictly smaller weight
  class forces `|E^B| < |SOOT|`. -/
theorem lem_weightclass (la μ : SP) (h : μ.Subset la) :
    (∀ F ∈ EB la μ, ∀ k, 1 ≤ k → k ≤ la.len →
      wtL (absRows (Phi F)) k = wtL (arrayRows F) (la.len + 1 - k)) ∧
    ((∃ a : ℕ → ℕ,
        ((EB la μ).filter fun F => ∀ k, wtL (arrayRows F) k = a k).card <
        ((SP.SOOTL la μ.parts).filter fun (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) =>
          ∀ k, 1 ≤ k → k ≤ la.len →
            ((univ.filter fun u => T.absv u = k).card = a (la.len + 1 - k))).card) →
      (EB la μ).card < SP.sootCard la μ) := by
  sorry

/-- **Lemma (lem:ground).** Cells of `T_0 = Φ(S_0)` with `|T_0| ≤ n+1-p` form the shifted diagram
  of `(μ_p, …, μ_ℓ)`; all entries are `≥ n+1-ℓ`. -/
theorem lem_ground (la μ : SP) (h : μ.Subset la) (p : ℕ) (hp : 1 ≤ p) (hpl : p ≤ μ.len) :
    shapeOf (((PhiRows la.len (groundRows μ.parts)).map fun row =>
        row.filter fun e => decide (e.1 ≤ la.len + 1 - p)).filter (· ≠ [])) =
      μ.parts.drop (p - 1) ∧
    ∀ row ∈ PhiRows la.len (groundRows μ.parts), ∀ e ∈ row, la.len + 1 - μ.len ≤ e.1 := by
  sorry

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

/-- **Theorem (thm:strict).** Strict inequality `|E^B| < |SOOT|` in cases (i), (ii). -/
theorem thm_strict (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len)
    (hcase : (μ.len = la.len ∧ 2 ≤ la.len ∧ ∃ i, 1 ≤ i ∧ i < la.len ∧ μ.part i < la.part i) ∨
      (μ.len < la.len ∧ 2 ≤ μ.part 0)) :
    (EB la μ).card < SP.sootCard la μ := by
  sorry

/-- **Theorem (thm:equality).** The equality cases of `|E^B| ≤ |SOOT|`. -/
theorem thm_equality (la μ : SP) (h : μ.Subset la) (hμ : 0 < μ.len) :
    ((EB la μ).card = SP.sootCard la μ ↔ μ.parts = [1] ∨ SP.sootCard la μ = 1) ∧
      ((EB la μ).card = SP.sootCard la μ ↔
        μ.parts = [1] ∨ (μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i)) ∧
      (SP.sootCard la μ = 1 ↔
        μ.len = la.len ∧ ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) := by
  sorry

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

/-- **Remark (rem:gap)** — cited (Haiman, Serrano): semistandard shifted mixed insertion is a
  bijection onto pairs `(P, Q)`, so `u(T)` exists for every `T ∈ MST_P(μ, n)`. -/
theorem umix_exists (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) :
    ∃ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ n) ∧ Pmix u = T ∧ Qmix u = superstandard μ.parts := by
  sorry

/-- **Proposition (prop:complement).** -/
theorem prop_complement (la μ : SP) (h : μ.Subset la) (T : STab) (hT : InSOOT la μ.parts T) :
    (∀ u u' : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) → (∀ x ∈ u', 1 ≤ x ∧ x ≤ la.len) →
      Pmix u = T → Qmix u = superstandard μ.parts →
      Pmix u' = T → Qmix u' = superstandard μ.parts → u = u') ∧
    ((∃ F ∈ EB la μ, Phi F = T) ↔
      ∃ u : List ℕ, (∀ x ∈ u, 1 ≤ x ∧ x ≤ la.len) ∧ Pmix u = T ∧
        Qmix u = superstandard μ.parts ∧ ComplementConds la μ u) := by
  sorry

/-! ## Type A mechanism -/

/-- An ordinary tableau of strict shape is valid in shifted position:
  `Y(a+1, t) > Y(a, t+1)` whenever row `a+1` has a `t`-th entry (0-based here). -/
def ValidShifted (Y : OTab) : Prop :=
  ∀ a t, t < (Y.getD (a + 1) []).length →
    (Y.getD a []).getD (t + 1) 0 < (Y.getD (a + 1) []).getD t 0

/-- **Proposition (prop:typeA).** -/
theorem prop_typeA (n : ℕ) (μ : SP) (X : OTab) (hX : IsUnprimedTab n μ.parts X) :
    (Unprimed (PhiRows n X) ↔ ValidShifted (evacA n X)) ∧
      (Unprimed (PhiRows n X) →
        absRows (PhiRows n X) = evacA n X ∧ PhiRows n (absRows (PhiRows n X)) = unprimedSTab X) := by
  sorry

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

/-- **Lemma (lem:evacinv).** `E` maps canonical `MST_P(μ, n)` to itself, reverses the weight,
  satisfies `st(E(T)) = ev(st(T))`, and is an involution. Proof in the note uses Haiman
  [Prop. 8.7, Cor. 6.3, Cor. 5.5, pp. 198–199] (cited). -/
theorem lem_evacinv (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) (hc : IsCanonical T) :
    InMSTP n μ.parts (shiftedEvac n T) ∧ IsCanonical (shiftedEvac n T) ∧
      (∀ k, 1 ≤ k → k ≤ n → wtL (absRows (shiftedEvac n T)) k = wtL (absRows T) (n + 1 - k)) ∧
      stdRows (shiftedEvac n T) = evStd (stdRows T) ∧
      shiftedEvac n (shiftedEvac n T) = T := by
  sorry

/-- **Lemma (lem:hook).** The first row of `E(S)` has at most `λ_{n+1-k}` entries `≤ k`. -/
theorem lem_hook (la μ : SP) (h : μ.Subset la)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ la.len) :
    (((shiftedEvac la.len (unprimedSTab (arrayRows F))).getD 0 []).filter
      fun e => decide (e.1 ≤ k)).length ≤ la.part (la.len - k) := by
  sorry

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
