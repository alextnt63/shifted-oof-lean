import ShiftedOOF.Ivanov
import ShiftedOOF.HookRows

set_option linter.style.header false

/-!
# Multivariate version: Proposition 2 (`z`-hooks) and Theorem B

`claims_AB.tex`, §4. Everything lives in the field `ℚ(z_0, z_1, …)`.
-/

namespace ShiftedOOF

open Finset MvPolynomial

/-- The field `ℚ(z_0, z_1, …)`. -/
abbrev ZField := FractionRing (MvPolynomial ℕ ℚ)

/-- The variable `z_c`. -/
noncomputable def z (c : ℕ) : ZField := algebraMap _ _ (X c : MvPolynomial ℕ ℚ)

/-- `a_k = z_0 + ⋯ + z_{k-2}`, i.e. `a_1 = 0` and `a_{c+2} - a_{c+1} = z_c`. -/
noncomputable def az (k : ℕ) : ZField := ∑ c ∈ range (k - 1), z c

/-- `z(S) = ∑_{v ∈ S} z_{c(v)}` for a set of cells `(row, content)`. -/
noncomputable def zS (S : Finset (ℕ × ℕ)) : ZField := ∑ v ∈ S, z v.2

/-- `z[p, q-1] = z_p + ⋯ + z_{q-1}` (`0` if `q ≤ p`). -/
noncomputable def zI (p q : ℕ) : ZField := ∑ c ∈ Ico p q, z c

theorem zS_eq (S : Finset (ℕ × ℕ)) : zS S = ((S.val.map (fun v => v.2)).map z).sum := by
  rw [Multiset.map_map]
  rfl

theorem az_succ (P : ℕ) : az (P + 1) = ∑ c ∈ range P, z c := by
  simp [az]

theorem zI_eq_sub {p q : ℕ} (h : p ≤ q) : zI p q = az (q + 1) - az (p + 1) := by
  rw [zI, az_succ, az_succ, Finset.sum_Ico_eq_sub _ h]

theorem zI_ne_zero {p q : ℕ} (h : p < q) : zI p q ≠ 0 := by
  have hz : zI p q = algebraMap (MvPolynomial ℕ ℚ) ZField (∑ c ∈ Ico p q, X c) := by
    simp [zI, z, map_sum]
  rw [hz]
  intro h0
  have h1 : (∑ c ∈ Ico p q, X c : MvPolynomial ℕ ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) ZField
    rw [h0, map_zero]
  have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
  simp only [map_sum, MvPolynomial.eval_X, sum_const, Nat.card_Ico, map_zero, nsmul_eq_mul,
    mul_one, Nat.cast_eq_zero] at h2
  omega

open Classical in
/-- **Proposition 2 (prop:hooks).** `H_a(λ) = ∏_{u ∈ λ} z(H_u)`. -/
theorem prop_hooks (la : SP) : Ha la az = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  -- the right side, row by row
  have hrhs : ∏ u ∈ SP.cells la, zS (SP.hookCells la u) =
      ∏ i ∈ range la.len, ∏ t ∈ range (la.part i), zS (SP.hookCells la (i, t)) := by
    unfold SP.cells
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext t
    have := la.part_le_sub_hr (Nat.zero_le i) (mem_range.mp hi)
    simp only [mem_filter, mem_range]
    omega
  rw [hrhs, Ha, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← Finset.prod_filter_mul_prod_filter_not (range (la.part i))
    (fun t => la.len ≤ i + 1 + t)]
  -- unbent hooks: `z(H_u) = a_{λ_i+1} - a_{λ_i-h+1}`, `h` over `unbentLens`
  have hunb : ∏ t ∈ (range (la.part i)).filter (fun t => la.len ≤ i + 1 + t),
      zS (SP.hookCells la (i, t)) =
      ∏ h ∈ la.unbentLens i, (az (la.part i + 1) - az (la.part i - h + 1)) := by
    rw [← la.image_hookLenU hi, Finset.prod_image (la.hookLenU_injOn i)]
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [SP.unbentDom, mem_filter, mem_range] at ht
    rw [zS_eq, la.hook_contents_unbent hi ht.1 ht.2, la.hook_card_unbent hi ht.1 ht.2]
    have hle : la.part i - la.hookLenU i t ≤ la.part i := Nat.sub_le _ _
    rw [show ((Ico (la.part i - la.hookLenU i t) (la.part i)).val.map z).sum =
      zI (la.part i - la.hookLenU i t) (la.part i) from rfl, zI_eq_sub hle]
  -- bent hooks: `z(H_u) = a_{λ_i+1} + a_{λ_j+1}`, `j > i`
  have hbent : ∏ t ∈ (range (la.part i)).filter (fun t => ¬ la.len ≤ i + 1 + t),
      zS (SP.hookCells la (i, t)) =
      ∏ j ∈ Ioo i la.len, (az (la.part i + 1) + az (la.part j + 1)) := by
    have hpi := la.part_le_sub_hr (i := i) (j := la.len - 1) (by omega) (by omega)
    have hp1 := la.part_pos_hr (k := la.len - 1) (by omega)
    refine Finset.prod_nbij' (fun t => i + 1 + t) (fun j => j - i - 1) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_range, mem_Ioo] at ht ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range, mem_Ioo] at hj ⊢
      omega
    · intro t ht
      omega
    · intro j hj
      simp only [mem_Ioo] at hj
      omega
    · intro t ht
      simp only [mem_filter, mem_range, not_le] at ht
      rw [zS_eq, la.hook_contents_bent ht.1 ht.2, Multiset.map_add, Multiset.sum_add,
        az_succ, az_succ]
      rfl
  -- the factorial power, with the factors `s = λ_k + 1` split off
  have hfac : facPow (az (la.part i + 1)) az (la.part i) =
      (∏ h ∈ la.unbentLens i, (az (la.part i + 1) - az (la.part i - h + 1))) *
        ∏ k ∈ Ioo i la.len, (az (la.part i + 1) - az (la.part k + 1)) := by
    have hrefl : facPow (az (la.part i + 1)) az (la.part i) =
        ∏ h ∈ Icc 1 (la.part i), (az (la.part i + 1) - az (la.part i - h + 1)) := by
      unfold facPow
      refine Finset.prod_nbij' (fun s => la.part i - s) (fun h => la.part i - h) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [mem_range, mem_Icc] at hs ⊢
        omega
      · intro h hh
        simp only [mem_range, mem_Icc] at hh ⊢
        omega
      · intro s hs
        simp only [mem_range] at hs
        omega
      · intro h hh
        simp only [mem_Icc] at hh
        omega
      · intro s hs
        simp only [mem_range] at hs
        rw [show la.part i - (la.part i - s) = s by omega]
    rw [hrefl, ← Finset.prod_filter_mul_prod_filter_not (Icc 1 (la.part i))
      (fun h => ∀ k, i < k → k < la.len → h ≠ la.part i - la.part k)]
    congr 1
    rw [la.unbentLens_compl i, Finset.prod_image (la.sub_part_injOn i)]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [mem_Ioo] at hk
    have := la.part_lt_hr hk.1 hk.2
    rw [Nat.sub_sub_self this.le]
  have hj : (∏ j ∈ range la.len, if i < j then
      (az (la.part i + 1) + az (la.part j + 1)) / (az (la.part i + 1) - az (la.part j + 1))
      else 1) =
      ∏ j ∈ Ioo i la.len,
        (az (la.part i + 1) + az (la.part j + 1)) / (az (la.part i + 1) - az (la.part j + 1)) := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  rw [hfac, hj, hunb, hbent, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [mem_Ioo] at hk
  have hlt := la.part_lt_hr hk.1 hk.2
  have hne : az (la.part i + 1) - az (la.part k + 1) ≠ 0 := by
    rw [← zI_eq_sub hlt.le]
    exact zI_ne_zero hlt
  field_simp

/-- The left side of Theorem B: `∑_{T ∈ SYT(λ/μ)} ∏_{k=1}^{N-m} 1 / z(T^{-1}[≥ k])`
  (labels are `0`-based here, so `T^{-1}[≥ k]` becomes `{u : T u ≥ k}`, `k = 0, …, N-m-1`). -/
noncomputable def lhsB (la μ : SP) : ZField :=
  ∑ T ∈ SP.SYT la μ, ∏ k ∈ range (SP.skewCells la μ).card,
    (∑ u : SP.skewCells la μ, if k ≤ (T u).val then z u.1.2 else 0)⁻¹

/-- The numerator on the right of Theorem B:
  `∑_{T ∈ SOOT} ∏_{unprimed} z[c, λ_r - 1] ∏_{primed} (z[0, λ_r - 1] + z[0, c - 1])`. -/
noncomputable def numB (la μ : SP) : ZField :=
  ∑ T ∈ SP.SOOTL la μ.parts, ∏ u,
    if T.pr u then zI 0 (la.toStrictPart.lam (T.r u)) + zI 0 (content u)
    else zI (content u) (la.toStrictPart.lam (T.r u))

/-! ## Proof of Theorem B

From Ivanov's Pieri rule (I3), vanishing and diagonal value (I2), and the symmetry of
`P_{μ;a}` (`ivanov_pieri_cited`, `ivanov_vanish_cited`, `ivanov_diag_cited` cited; `ppoly_symm`
proved from the cited `ivanov_Q_tab_cited`). -/

/-! ### Nonvanishing via evaluation at `z ≡ 1` -/

theorem ne_zero_of_eval_B (p : MvPolynomial ℕ ℚ) (h : eval (fun _ => (1 : ℚ)) p ≠ 0) :
    algebraMap (MvPolynomial ℕ ℚ) ZField p ≠ 0 := by
  intro h0
  apply h
  have : p = 0 := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) ZField
    rw [h0, map_zero]
  rw [this, map_zero]

theorem az_eq_B (k : ℕ) :
    az k = algebraMap (MvPolynomial ℕ ℚ) ZField (∑ c ∈ range (k - 1), X c) := by
  simp [az, z, map_sum]

theorem zI_eq_B (p q : ℕ) :
    zI p q = algebraMap (MvPolynomial ℕ ℚ) ZField (∑ c ∈ Ico p q, X c) := by
  simp [zI, z, map_sum]

/-- The sequence `a` of Theorem B, with the unused `a 0` moved off the other values. -/
noncomputable def seq_B (k : ℕ) : ZField := if k = 0 then -1 else az k

@[simp] theorem seq_succ_B (k : ℕ) : seq_B (k + 1) = az (k + 1) := by simp [seq_B]

theorem az_one_B : az 1 = 0 := by simp [az]

theorem seq_one_B : seq_B 1 = 0 := by simp [seq_B, az]

theorem seq_injective_B : Function.Injective seq_B := by
  have key : ∀ j k : ℕ, j < k → seq_B j ≠ seq_B k := by
    intro j k hjk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hk : k ≠ 0 := by omega
      simp only [seq_B, hk, ite_false, ite_true, az_eq_B]
      intro h
      have h2 : algebraMap (MvPolynomial ℕ ℚ) ZField (C (-1) - ∑ c ∈ range (k - 1), X c) = 0 := by
        rw [map_sub, ← h, map_neg, map_one]
        simp
      refine ne_zero_of_eval_B _ ?_ h2
      simp only [map_sub, eval_C, map_sum, eval_X, sum_const, card_range, nsmul_eq_mul, mul_one]
      have : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by positivity
      linarith
    · simp only [seq_B, show j ≠ 0 by omega, show k ≠ 0 by omega, ite_false]
      intro h
      have := zI_ne_zero (p := j - 1) (q := k - 1) (by omega)
      rw [zI_eq_sub (by omega), show k - 1 + 1 = k by omega, show j - 1 + 1 = j by omega, h,
        sub_self] at this
      exact this rfl
  intro j k h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key j k hlt h
  · exact key k j hlt h.symm

/-! ### Adding a box -/

theorem bump_getD_B (l : List ℕ) (i j : ℕ) (hi : i ≤ l.length) :
    (bump l i).getD j 0 = l.getD j 0 + if j = i then 1 else 0 := by
  unfold bump
  split_ifs with h1 h2 h2
  · subst h2
    simp [List.getD_eq_getElem?_getD, h1]
  · simp [List.getD_eq_getElem?_getD, Ne.symm h2]
  · subst h2
    have : j = l.length := by omega
    subst this
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with h3
    · simp
    · have : l.length < j ∨ l.length = j := by omega
      rcases this with h4 | h4
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (show l.length ≤ j by omega)]
        rfl
      · omega

theorem bump_length_B (l : List ℕ) (i : ℕ) :
    (bump l i).length = if i < l.length then l.length else l.length + 1 := by
  unfold bump
  split_ifs <;> simp

theorem bump_pos_B (ν : SP) (i : ℕ) : ∀ p ∈ bump ν.parts i, 0 < p := by
  intro p hp
  unfold bump at hp
  split_ifs at hp
  · rcases List.mem_or_eq_of_mem_set hp with h | h
    · exact ν.pos p h
    · omega
  · rcases List.mem_append.mp hp with h | h
    · exact ν.pos p h
    · simp at h; omega


/-! ### Skew cells and strictness after adding a box -/

theorem mem_skewCells_mk_B {la ν : SP} {i t : ℕ} :
    (i, t) ∈ SP.skewCells la ν ↔ i < la.len ∧ t < la.part i ∧ ν.part i ≤ t := by
  unfold SP.skewCells
  rw [mem_filter, SP.mem_cells_hr]
  simp only [and_assoc]

theorem pairwise_gt_iff_B (l : List ℕ) :
    l.Pairwise (· > ·) ↔ ∀ a b, a < b → b < l.length → l.getD b 0 < l.getD a 0 := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b hab hb
    have := h a b (by omega) hb hab
    rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ (show a < l.length by omega)]
    exact this
  · intro h a b ha hb hab
    have := h a b hab hb
    rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ ha] at this
    exact this

theorem bump_strict_iff_B (ν : SP) (i : ℕ) (hi : i ≤ ν.len) :
    (bump ν.parts i).Pairwise (· > ·) ↔ (i = 0 ∨ ν.part i + 1 < ν.part (i - 1)) := by
  rw [pairwise_gt_iff_B, bump_length_B]
  have hg : ∀ j, (bump ν.parts i).getD j 0 = ν.part j + if j = i then 1 else 0 :=
    fun j => bump_getD_B _ _ _ hi
  simp only [hg]
  have hlen : ν.parts.length = ν.len := rfl
  rw [hlen]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact Or.inl h0
    · right
      have := h (i - 1) i (by omega) (by split_ifs <;> omega)
      split_ifs at this <;> omega
  · intro h a b hab hb
    have hb' : b < ν.len ∨ (b = ν.len ∧ i = ν.len) := by split_ifs at hb <;> omega
    rcases hb' with hb' | ⟨hb1, hb2⟩
    · have h1 := ν.part_lt_hr hab hb'
      by_cases hbi : b = i
      · subst hbi
        rcases h with h | h
        · omega
        · have hm := ν.part_le_sub_hr (i := a) (j := b - 1) (by omega) (by omega)
          split_ifs <;> omega
      · split_ifs <;> omega
    · have hbi : b = i := by omega
      subst hbi
      rcases h with h | h
      · omega
      · have hm := ν.part_le_sub_hr (i := a) (j := b - 1) (by omega) (by omega)
        split_ifs <;> omega

/-- `ν` with one box added in row `i` (`ν` itself if the result is not strict). -/
def bumpSP_B (ν : SP) (i : ℕ) : SP :=
  if h : (bump ν.parts i).Pairwise (· > ·) then ⟨bump ν.parts i, h, bump_pos_B ν i⟩ else ν

theorem bumpSP_parts_B (ν : SP) (i : ℕ) (h : (bump ν.parts i).Pairwise (· > ·)) :
    (bumpSP_B ν i).parts = bump ν.parts i := by
  simp [bumpSP_B, h]

theorem bumpSP_part_B (ν : SP) (i j : ℕ) (hi : i ≤ ν.len)
    (h : (bump ν.parts i).Pairwise (· > ·)) :
    (bumpSP_B ν i).part j = ν.part j + if j = i then 1 else 0 := by
  rw [SP.part, bumpSP_parts_B ν i h]
  exact bump_getD_B _ _ _ hi

theorem bumpSP_len_B (ν : SP) (i : ℕ) (h : (bump ν.parts i).Pairwise (· > ·)) :
    (bumpSP_B ν i).len = if i < ν.len then ν.len else ν.len + 1 := by
  rw [SP.len, bumpSP_parts_B ν i h]
  exact bump_length_B _ _

/-- Adding a box in row `i` gives a strict partition inside `λ`. -/
def good_B (la ν : SP) (i : ℕ) : Prop :=
  (bump ν.parts i).Pairwise (· > ·) ∧ (bumpSP_B ν i).Subset la

/-- The cell labelled `0` in a standard tableau of `λ/ν` is an addable corner of `ν`. -/
theorem zero_cell_B (la ν : SP) (hν : ν.Subset la)
    (T : SP.skewCells la ν → Fin (SP.skewCells la ν).card) (hT : SP.IsSYT la ν T)
    (c : ℕ × ℕ) (hc : c ∈ SP.skewCells la ν) (h0 : (T ⟨c, hc⟩).val = 0) :
    c.2 = ν.part c.1 ∧ c.1 ≤ ν.len ∧ good_B la ν c.1 := by
  obtain ⟨i, t⟩ := c
  have hc' := mem_skewCells_mk_B.mp hc
  obtain ⟨hi, ht, hνt⟩ := hc'
  have hrow : ∀ s, (i, s) ∈ SP.skewCells la ν → t = s + 1 → False := by
    intro s hs hts
    have := hT.2.1 ⟨(i, s), hs⟩ ⟨(i, t), hc⟩ rfl hts
    rw [Fin.lt_def, h0] at this
    omega
  have hcol : ∀ s, 1 ≤ i → (i - 1, s) ∈ SP.skewCells la ν → t + 1 = s → False := by
    intro s h1 hs hts
    have := hT.2.2 ⟨(i - 1, s), hs⟩ ⟨(i, t), hc⟩ (by dsimp only; omega) hts
    rw [Fin.lt_def, h0] at this
    omega
  dsimp only
  have ht0 : t = ν.part i := by
    by_contra hne
    exact hrow (t - 1) (mem_skewCells_mk_B.mpr ⟨hi, by omega, by omega⟩) (by omega)
  have hile : i ≤ ν.len := by
    by_contra hlt
    have h0' : ν.part i = 0 := ν.part_eq_zero_hr (by omega)
    have h1' : ν.part (i - 1) = 0 := ν.part_eq_zero_hr (by omega)
    have := la.part_lt_hr (i := i - 1) (j := i) (by omega) hi
    exact hcol 1 (by omega) (mem_skewCells_mk_B.mpr ⟨by omega, by omega, by omega⟩) (by omega)
  have hstrict : (bump ν.parts i).Pairwise (· > ·) := by
    rw [bump_strict_iff_B ν i hile]
    by_contra hne
    push Not at hne
    have := la.part_lt_hr (i := i - 1) (j := i) (by omega) hi
    exact hcol (ν.part i + 1) (by omega)
      (mem_skewCells_mk_B.mpr ⟨by omega, by omega, by omega⟩) (by omega)
  refine ⟨ht0, hile, hstrict, ?_, fun j => ?_⟩
  · rw [bumpSP_len_B ν i hstrict]
    have := hν.1
    split_ifs <;> omega
  · rw [bumpSP_part_B ν i j hile hstrict]
    have := hν.2 j
    split_ifs with hj
    · subst hj
      omega
    · omega

/-- An addable corner: the cell `(i, ν_i)`, and what removing it does. -/
theorem corner_B (la ν : SP) (i : ℕ) (hi : i ≤ ν.len) (hg : good_B la ν i) :
    (i, ν.part i) ∈ SP.skewCells la ν ∧
    SP.skewCells la (bumpSP_B ν i) = (SP.skewCells la ν).erase (i, ν.part i) ∧
    (∀ u ∈ SP.skewCells la ν, ¬ ((i, ν.part i).1 = u.1 ∧ (i, ν.part i).2 = u.2 + 1)) ∧
    (∀ u ∈ SP.skewCells la ν, ¬ ((i, ν.part i).1 = u.1 + 1 ∧ (i, ν.part i).2 + 1 = u.2)) := by
  obtain ⟨hs, hsub⟩ := hg
  have hpi := hsub.2 i
  rw [bumpSP_part_B ν i i hi hs] at hpi
  simp only [ite_true] at hpi
  have hil : i < la.len := by
    by_contra h
    rw [la.part_eq_zero_hr (by omega)] at hpi
    omega
  have hstr := (bump_strict_iff_B ν i hi).mp hs
  refine ⟨mem_skewCells_mk_B.mpr ⟨hil, by omega, le_refl _⟩, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    rw [mem_erase, mem_skewCells_mk_B, mem_skewCells_mk_B, bumpSP_part_B ν i a hi hs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, h2, ?_⟩
      · intro heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp at h3
      · split_ifs at h3 <;> omega
    · rintro ⟨hne, h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      split_ifs with h
      · subst h
        have : b ≠ ν.part a := fun hb => hne (by rw [hb])
        omega
      · omega
  · rintro ⟨a, b⟩ hu ⟨h1, h2⟩
    rw [mem_skewCells_mk_B] at hu
    dsimp only at h1 h2
    subst h1
    omega
  · rintro ⟨a, b⟩ hu ⟨h1, h2⟩
    rw [mem_skewCells_mk_B] at hu
    dsimp only at h1 h2
    rcases hstr with h | h
    · omega
    · have : a = i - 1 := by omega
      subst this
      omega

/-! ### Removing the cell labelled `0` from a standard tableau (generic finsets) -/

section corner

variable {S S' : Finset (ℕ × ℕ)} {c0 : ℕ × ℕ}

/-- Standard tableau on an arbitrary finite set of cells (same conditions as `SP.IsSYT`). -/
def IsSYTS_B (S : Finset (ℕ × ℕ)) (T : S → Fin S.card) : Prop :=
  Function.Bijective T ∧
    (∀ u v : S, v.1.1 = u.1.1 → v.1.2 = u.1.2 + 1 → T u < T v) ∧
    (∀ u v : S, v.1.1 = u.1.1 + 1 → v.1.2 + 1 = u.1.2 → T u < T v)

/-- `z(T^{-1}[≥ k])`. -/
noncomputable def facS_B (S : Finset (ℕ × ℕ)) (T : S → Fin S.card) (k : ℕ) : ZField :=
  ∑ u : S, if k ≤ (T u).val then z u.1.2 else 0

/-- The label of a cell, `0` off the shape. -/
def labS_B (S : Finset (ℕ × ℕ)) (T : S → Fin S.card) (u : ℕ × ℕ) : ℕ :=
  if h : u ∈ S then (T ⟨u, h⟩).val else 0

theorem facS_eq_B (S : Finset (ℕ × ℕ)) (T : S → Fin S.card) (k : ℕ) :
    facS_B S T k = ∑ u ∈ S, if k ≤ labS_B S T u then z u.2 else 0 := by
  rw [← Finset.sum_coe_sort S]
  unfold facS_B
  refine Fintype.sum_congr _ _ fun u => ?_
  simp [labS_B, u.2]

theorem card_erase_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) : S.card = S'.card + 1 := by
  rw [hS, card_erase_of_mem hc0]
  have := card_pos.mpr ⟨c0, hc0⟩
  omega

theorem mem_of_mem_B (hS : S' = S.erase c0) (u : S') : u.1 ∈ S := by
  obtain ⟨v, hv⟩ := u
  subst hS
  exact (mem_erase.mp hv).2

theorem ne_of_mem_B (hS : S' = S.erase c0) (u : S') : u.1 ≠ c0 := by
  obtain ⟨v, hv⟩ := u
  subst hS
  exact (mem_erase.mp hv).1

theorem mem_erase_B (hS : S' = S.erase c0) (u : S) (h : u.1 ≠ c0) : u.1 ∈ S' := by
  rw [hS]
  exact mem_erase.mpr ⟨h, u.2⟩

/-- Remove the cell labelled `0` and lower all labels by one. -/
def restrictS_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S → Fin S.card) :
    S' → Fin S'.card :=
  fun u => ⟨(T ⟨u.1, mem_of_mem_B hS u⟩).val - 1, by
    have h1 := (T ⟨u.1, mem_of_mem_B hS u⟩).isLt
    have h2 := card_erase_B hS hc0
    have h3 : 0 < S'.card := card_pos.mpr ⟨u.1, u.2⟩
    omega⟩

/-- Put the label `0` on `c0` and raise all other labels by one. -/
def extendS_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S' → Fin S'.card) :
    S → Fin S.card :=
  fun u => if h : u.1 = c0 then ⟨0, card_pos.mpr ⟨c0, hc0⟩⟩ else
    ⟨(T ⟨u.1, mem_erase_B hS u h⟩).val + 1, by
      have h1 := (T ⟨u.1, mem_erase_B hS u h⟩).isLt
      have h2 := card_erase_B hS hc0
      omega⟩

theorem extendS_val_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S' → Fin S'.card) (u : S) :
    (extendS_B hS hc0 T u).val =
      if h : u.1 = c0 then 0 else (T ⟨u.1, mem_erase_B hS u h⟩).val + 1 := by
  unfold extendS_B
  split_ifs <;> rfl

theorem restrict_extend_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S' → Fin S'.card) :
    restrictS_B hS hc0 (extendS_B hS hc0 T) = T := by
  funext u
  apply Fin.ext
  have hu := ne_of_mem_B hS u
  simp only [restrictS_B, extendS_val_B, hu, dite_false]
  simp

theorem val_ne_zero_B {T : S → Fin S.card} (hinj : Function.Injective T) (hc0 : c0 ∈ S)
    (h0 : (T ⟨c0, hc0⟩).val = 0) (u : S) (hu : u.1 ≠ c0) : (T u).val ≠ 0 := by
  intro h
  apply hu
  have : T u = T ⟨c0, hc0⟩ := Fin.ext (by rw [h, h0])
  exact congrArg Subtype.val (hinj this)

theorem extend_restrict_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S → Fin S.card)
    (hinj : Function.Injective T) (h0 : (T ⟨c0, hc0⟩).val = 0) :
    extendS_B hS hc0 (restrictS_B hS hc0 T) = T := by
  funext u
  apply Fin.ext
  rw [extendS_val_B]
  by_cases hu : u.1 = c0
  · rw [dif_pos hu]
    have : u = ⟨c0, hc0⟩ := Subtype.ext hu
    subst this
    exact h0.symm
  · rw [dif_neg hu]
    have := val_ne_zero_B hinj hc0 h0 u hu
    simp only [restrictS_B, Subtype.coe_eta]
    omega

theorem restrict_syt_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S → Fin S.card)
    (hT : IsSYTS_B S T) (h0 : (T ⟨c0, hc0⟩).val = 0) :
    IsSYTS_B S' (restrictS_B hS hc0 T) := by
  have hne : ∀ u : S', (T ⟨u.1, mem_of_mem_B hS u⟩).val ≠ 0 := fun u =>
    val_ne_zero_B hT.1.1 hc0 h0 _ (ne_of_mem_B hS u)
  have hinj : Function.Injective (restrictS_B hS hc0 T) := by
    intro u v huv
    have h := congrArg Fin.val huv
    simp only [restrictS_B] at h
    have hu := hne u
    have hv := hne v
    have : T ⟨u.1, mem_of_mem_B hS u⟩ = T ⟨v.1, mem_of_mem_B hS v⟩ := Fin.ext (by omega)
    exact Subtype.ext (Subtype.mk.inj (hT.1.1 this))
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩, ?_, ?_⟩
  · intro u v h1 h2
    have := hT.2.1 ⟨u.1, mem_of_mem_B hS u⟩ ⟨v.1, mem_of_mem_B hS v⟩ h1 h2
    have hu := hne u
    have hv := hne v
    rw [Fin.lt_def] at this ⊢
    simp only [restrictS_B]
    omega
  · intro u v h1 h2
    have := hT.2.2 ⟨u.1, mem_of_mem_B hS u⟩ ⟨v.1, mem_of_mem_B hS v⟩ h1 h2
    have hu := hne u
    have hv := hne v
    rw [Fin.lt_def] at this ⊢
    simp only [restrictS_B]
    omega

theorem extend_syt_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S)
    (hrow : ∀ u ∈ S, ¬ (c0.1 = u.1 ∧ c0.2 = u.2 + 1))
    (hcol : ∀ u ∈ S, ¬ (c0.1 = u.1 + 1 ∧ c0.2 + 1 = u.2))
    (T : S' → Fin S'.card) (hT : IsSYTS_B S' T) : IsSYTS_B S (extendS_B hS hc0 T) := by
  have hinj : Function.Injective (extendS_B hS hc0 T) := by
    intro u v huv
    have h := congrArg Fin.val huv
    rw [extendS_val_B, extendS_val_B] at h
    by_cases hu : u.1 = c0 <;> by_cases hv : v.1 = c0
    · exact Subtype.ext (hu.trans hv.symm)
    · rw [dif_pos hu, dif_neg hv] at h
      omega
    · rw [dif_neg hu, dif_pos hv] at h
      omega
    · rw [dif_neg hu, dif_neg hv] at h
      have := hT.1.1 (Fin.ext (by omega) :
        T ⟨u.1, mem_erase_B hS u hu⟩ = T ⟨v.1, mem_erase_B hS v hv⟩)
      exact Subtype.ext (Subtype.mk.inj this)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩, ?_, ?_⟩
  · intro u v h1 h2
    rw [Fin.lt_def, extendS_val_B, extendS_val_B]
    by_cases hv : v.1 = c0
    · exact (hrow u.1 u.2 ⟨by rw [← hv]; exact h1, by rw [← hv]; exact h2⟩).elim
    · rw [dif_neg hv]
      by_cases hu : u.1 = c0
      · rw [dif_pos hu]
        omega
      · rw [dif_neg hu]
        have := hT.2.1 ⟨u.1, mem_erase_B hS u hu⟩ ⟨v.1, mem_erase_B hS v hv⟩ h1 h2
        rw [Fin.lt_def] at this
        omega
  · intro u v h1 h2
    rw [Fin.lt_def, extendS_val_B, extendS_val_B]
    by_cases hv : v.1 = c0
    · exact (hcol u.1 u.2 ⟨by rw [← hv]; exact h1, by rw [← hv]; exact h2⟩).elim
    · rw [dif_neg hv]
      by_cases hu : u.1 = c0
      · rw [dif_pos hu]
        omega
      · rw [dif_neg hu]
        have := hT.2.2 ⟨u.1, mem_erase_B hS u hu⟩ ⟨v.1, mem_erase_B hS v hv⟩ h1 h2
        rw [Fin.lt_def] at this
        omega

theorem facS_restrict_B (hS : S' = S.erase c0) (hc0 : c0 ∈ S) (T : S → Fin S.card)
    (hinj : Function.Injective T) (h0 : (T ⟨c0, hc0⟩).val = 0) (k : ℕ) :
    facS_B S T (k + 1) = facS_B S' (restrictS_B hS hc0 T) k := by
  rw [facS_eq_B, facS_eq_B, ← add_sum_erase S _ hc0, ← hS]
  have hc : labS_B S T c0 = 0 := by simp [labS_B, hc0, h0]
  rw [hc, if_neg (by omega), zero_add]
  refine sum_congr rfl fun u hu => ?_
  have huS : u ∈ S := mem_of_mem_B hS ⟨u, hu⟩
  have hne := val_ne_zero_B hinj hc0 h0 ⟨u, huS⟩ (ne_of_mem_B hS ⟨u, hu⟩)
  have hl : labS_B S T u = labS_B S' (restrictS_B hS hc0 T) u + 1 := by
    simp only [labS_B, huS, hu, dite_true, restrictS_B]
    omega
  rw [hl]
  simp only [Nat.add_le_add_iff_right]

end corner

/-! ### The recursion for the left side of Theorem B -/

theorem lhsB_eq_B (la ν : SP) :
    lhsB la ν = ∑ T ∈ SP.SYT la ν,
      ∏ k ∈ range (SP.skewCells la ν).card, (facS_B _ T k)⁻¹ := rfl

theorem zS_eq_alg_B (S : Finset (ℕ × ℕ)) :
    zS S = algebraMap (MvPolynomial ℕ ℚ) ZField (∑ v ∈ S, X v.2) := by
  simp [zS, z, map_sum]

theorem zS_ne_zero_B {S : Finset (ℕ × ℕ)} (h : S.Nonempty) : zS S ≠ 0 := by
  rw [zS_eq_alg_B]
  apply ne_zero_of_eval_B
  simp only [map_sum, eval_X, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_pos.mpr h).ne'

theorem sum_corner_B (la ν ρ : SP) (c0 : ℕ × ℕ) (hc0 : c0 ∈ SP.skewCells la ν)
    (hS : SP.skewCells la ρ = (SP.skewCells la ν).erase c0)
    (hrow : ∀ u ∈ SP.skewCells la ν, ¬ (c0.1 = u.1 ∧ c0.2 = u.2 + 1))
    (hcol : ∀ u ∈ SP.skewCells la ν, ¬ (c0.1 = u.1 + 1 ∧ c0.2 + 1 = u.2)) :
    ∑ T ∈ (SP.SYT la ν).filter (fun T => (T ⟨c0, hc0⟩).val = 0),
      ∏ k ∈ range (SP.skewCells la ρ).card, (facS_B _ T (k + 1))⁻¹ = lhsB la ρ := by
  rw [lhsB_eq_B]
  refine Finset.sum_nbij' (restrictS_B hS hc0) (extendS_B hS hc0) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT ⊢
    exact restrict_syt_B hS hc0 T hT.1 hT.2
  · intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT ⊢
    refine ⟨extend_syt_B hS hc0 hrow hcol T hT, ?_⟩
    rw [extendS_val_B, dif_pos rfl]
  · intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT
    exact extend_restrict_B hS hc0 T hT.1.1.1 hT.2
  · intro T _
    exact restrict_extend_B hS hc0 T
  · intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT
    refine prod_congr rfl fun k _ => ?_
    rw [facS_restrict_B hS hc0 T hT.1.1.1 hT.2 k]

open Classical in
theorem lhsB_rec_B (la ν : SP) (hν : ν.Subset la) (hne : (SP.skewCells la ν).Nonempty) :
    lhsB la ν * zS (SP.skewCells la ν) =
      ∑ i ∈ range (ν.len + 1), if good_B la ν i then lhsB la (bumpSP_B ν i) else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, (SP.skewCells la ν).card = m + 1 :=
    ⟨(SP.skewCells la ν).card - 1, by have := card_pos.mpr hne; omega⟩
  have hz := zS_ne_zero_B hne
  -- step 1: peel off the factor `k = 0`
  have step1 : lhsB la ν * zS (SP.skewCells la ν) =
      ∑ T ∈ SP.SYT la ν, ∏ k ∈ range m, (facS_B _ T (k + 1))⁻¹ := by
    rw [lhsB_eq_B, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [show range (SP.skewCells la ν).card = range (m + 1) by rw [hm], prod_range_succ',
      mul_assoc]
    have h0 : facS_B _ T 0 = zS (SP.skewCells la ν) := by
      rw [facS_eq_B]
      simp [zS]
    rw [h0, inv_mul_cancel₀ hz, mul_one]
  -- the row of the cell labelled `0`
  let P : ℕ → (SP.skewCells la ν → Fin (SP.skewCells la ν).card) → Prop := fun i T =>
    ∃ c, ∃ h : c ∈ SP.skewCells la ν, c.1 = i ∧ (T ⟨c, h⟩).val = 0
  have hex : ∀ T ∈ SP.SYT la ν, ∃ i ∈ range (ν.len + 1), P i T ∧
      ∀ j, P j T → j = i := by
    intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT
    obtain ⟨⟨c, hc⟩, hc0⟩ := hT.1.2 ⟨0, by omega⟩
    have h0 : (T ⟨c, hc⟩).val = 0 := by rw [hc0]
    obtain ⟨-, hle, -⟩ := zero_cell_B la ν hν T hT c hc h0
    refine ⟨c.1, mem_range.mpr (by omega), ⟨c, hc, rfl, h0⟩, ?_⟩
    rintro j ⟨d, hd, rfl, hd0⟩
    have : T ⟨d, hd⟩ = T ⟨c, hc⟩ := Fin.ext (by rw [hd0, h0])
    have := congrArg Subtype.val (hT.1.1 this)
    rw [show d = c from this]
  have step2 : ∑ T ∈ SP.SYT la ν, ∏ k ∈ range m, (facS_B _ T (k + 1))⁻¹ =
      ∑ i ∈ range (ν.len + 1), ∑ T ∈ (SP.SYT la ν).filter (P i),
        ∏ k ∈ range m, (facS_B _ T (k + 1))⁻¹ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨i, hi, hPi, huniq⟩ := hex T hT
    rw [sum_eq_single_of_mem i hi (fun j _ hji => if_neg (fun hj => hji (huniq j hj))),
      if_pos hPi]
  rw [step1, step2]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ ν.len := by rw [mem_range] at hi; omega
  split_ifs with hg
  · obtain ⟨hc0, hS', hrow, hcol⟩ := corner_B la ν i hi' hg
    have hcard' : (SP.skewCells la (bumpSP_B ν i)).card = m := by
      rw [hS', card_erase_of_mem hc0, hm]
      rfl
    rw [← sum_corner_B la ν (bumpSP_B ν i) _ hc0 hS' hrow hcol, hcard']
    congr 1
    apply Finset.filter_congr
    intro T hT
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      have hz0 := (zero_cell_B la ν hν T hT c hc h2).1
      have : c = (i, ν.part i) := Prod.ext h1 (by rw [hz0, h1])
      subst this
      exact h2
    · intro h
      exact ⟨_, hc0, rfl, h⟩
  · apply sum_eq_zero
    intro T hT
    exfalso
    rw [mem_filter] at hT
    obtain ⟨c, hc, h1, h2⟩ := hT.2
    have hT1 := hT.1
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT1
    have := (zero_cell_B la ν hν T hT1 c hc h2).2.2
    rw [h1] at this
    exact hg this


/-! ### Evaluating Ivanov's recursion at `x(λ)` -/

theorem zS_skew_B (la ν : SP) (hν : ν.Subset la) :
    zS (SP.skewCells la ν) = ∑ i ∈ range la.len, (az (la.part i + 1) - az (ν.part i + 1)) := by
  unfold zS SP.skewCells SP.cells
  rw [filter_filter, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← zI_eq_sub (hν.2 i), zI, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  have := la.part_le_sub_hr (Nat.zero_le i) hi
  simp only [mem_filter, mem_range, mem_Ico]
  omega

theorem eval_pieri_factor_B (la ν : SP) (hν : ν.Subset la) :
    eval (xOf la seq_B) (∑ i, X i - ∑ j ∈ range ν.len, C (seq_B (ν.part j + 1)) :
      MvPolynomial (Fin la.len) ZField) = zS (SP.skewCells la ν) := by
  rw [zS_skew_B la ν hν, sum_sub_distrib]
  simp only [map_sub, map_sum, eval_X, eval_C, xOf, seq_succ_B]
  rw [Fin.sum_univ_eq_sum_range (fun i => az (la.part i + 1))]
  congr 1
  apply sum_subset
  · intro j
    simp only [mem_range]
    have := hν.1
    omega
  · intro j _ hj'
    simp only [mem_range, not_lt] at hj'
    rw [ν.part_eq_zero_hr hj', az_one_B]

theorem eq_of_skew_empty_B (la ν : SP) (hν : ν.Subset la) (h0 : SP.skewCells la ν = ∅) :
    ν = la := by
  have hpart : ∀ i, i < la.len → ν.part i = la.part i := by
    intro i hi
    by_contra hne
    have hlt : ν.part i < la.part i := lt_of_le_of_ne (hν.2 i) hne
    have : (i, ν.part i) ∈ SP.skewCells la ν := mem_skewCells_mk_B.mpr ⟨hi, hlt, le_refl _⟩
    rw [h0] at this
    simp at this
  have hlen : ν.len = la.len := by
    apply le_antisymm hν.1
    by_contra hlt
    push Not at hlt
    have h1 := hpart ν.len hlt
    rw [ν.part_eq_zero_hr le_rfl] at h1
    have := la.part_pos_hr hlt
    omega
  apply SP.ext
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← SP.part_eq_getElem_hr ν h1, ← SP.part_eq_getElem_hr la h2]
  exact hpart i h2

theorem lhsB_empty_B (la ν : SP) (h0 : SP.skewCells la ν = ∅) : lhsB la ν = 1 := by
  have hc : (SP.skewCells la ν).card = 0 := by rw [h0]; rfl
  rw [lhsB_eq_B, show range (SP.skewCells la ν).card = ∅ by rw [hc]; rfl]
  simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one]
  have hall : SP.SYT la ν = univ := by
    apply eq_univ_of_forall
    intro T
    simp only [SP.SYT, mem_filter, mem_univ, true_and]
    have hS : ∀ u : SP.skewCells la ν, False := fun ⟨v, hv⟩ => by
      rw [h0] at hv
      simp at hv
    refine ⟨⟨fun u => (hS u).elim, fun b => ?_⟩, fun u => (hS u).elim, fun u => (hS u).elim⟩
    have := b.isLt
    omega
  rw [hall, card_univ, Fintype.card_fun, Fintype.card_coe, hc]
  simp

theorem Ha_seq_B (la : SP) : Ha la seq_B = Ha la az := by
  simp only [Ha, facPow, seq_succ_B]

open Classical in
/-- The value of `P_{ν;a}` at `x(λ)` is `H_a(λ)` times the left side of Theorem B. -/
theorem eval_P_B (la : SP) (m : ℕ) : ∀ ν : SP, ν.Subset la → (SP.skewCells la ν).card = m →
    eval (xOf la seq_B) (Ppoly la.len ν.parts seq_B) = Ha la seq_B * lhsB la ν := by
  induction m with
  | zero =>
    intro ν hν hc
    have h0 : SP.skewCells la ν = ∅ := card_eq_zero.mp hc
    rw [lhsB_empty_B la ν h0, mul_one, eq_of_skew_empty_B la ν hν h0]
    exact ivanov_diag_cited la seq_B seq_one_B seq_injective_B
  | succ m ih =>
    intro ν hν hc
    have hne : (SP.skewCells la ν).Nonempty := card_pos.mp (by omega)
    have hz := zS_ne_zero_B hne
    have hp := congrArg (eval (xOf la seq_B)) (ivanov_pieri_cited la.len ν seq_B seq_one_B)
    rw [map_mul, eval_pieri_factor_B la ν hν, map_sum] at hp
    apply mul_right_cancel₀ hz
    rw [hp, mul_assoc, lhsB_rec_B la ν hν hne, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ ν.len := by rw [mem_range] at hi; omega
    by_cases hs : (bump ν.parts i).Pairwise (· > ·)
    · have hρ : (bumpSP_B ν i).parts = bump ν.parts i := bumpSP_parts_B ν i hs
      by_cases hsub : (bumpSP_B ν i).Subset la
      · have hg : good_B la ν i := ⟨hs, hsub⟩
        obtain ⟨hc0, hS', -, -⟩ := corner_B la ν i hi' hg
        have hcard : (SP.skewCells la (bumpSP_B ν i)).card = m := by
          rw [hS', card_erase_of_mem hc0, hc]
          rfl
        have := ih (bumpSP_B ν i) hsub hcard
        rw [hρ] at this
        simp only [hs, hg, ↓reduceIte, this]
      · have hg : ¬ good_B la ν i := fun h => hsub h.2
        have := ivanov_vanish_cited la (bumpSP_B ν i) seq_B seq_one_B seq_injective_B hsub
        rw [hρ] at this
        simp only [hs, hg, ↓reduceIte, this, mul_zero]
    · have hg : ¬ good_B la ν i := fun h => hs h.1
      simp only [hs, hg, ↓reduceIte, map_zero, mul_zero]

/-! ### Reversing the variables and expanding by tableaux -/

/-- The cell weight after reversal: `a_{λ_r+1} ± a_{c+1}`. -/
noncomputable def w_B (la : SP) {ℓ : ℕ} {μ : Fin ℓ → ℕ} (T : Filling la.len ℓ μ)
    (u : Cell ℓ μ) : ZField :=
  if T.pr u then az (la.toStrictPart.lam (T.r u) + 1) + az (content u + 1)
  else az (la.toStrictPart.lam (T.r u) + 1) - az (content u + 1)

theorem eval_rev_B (la μ : SP) :
    eval (xOf la seq_B) (Ppoly la.len μ.parts seq_B) =
      ∑ T ∈ SP.MSTPL la.len μ.parts, ∏ u, w_B la T u := by
  rw [← ppoly_symm la.len μ seq_B seq_one_B Fin.revPerm, eval_rename]
  unfold Ppoly
  rw [map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun u _ => ?_
  have hp : la.part (Fin.rev (T u).1 : ℕ) = la.toStrictPart.lam (T.r u) := by
    simp only [SP.toStrictPart, Filling.r, Fin.val_rev]
    congr 1
  unfold cellPoly w_B
  split_ifs <;>
    simp only [map_add, map_sub, eval_X, eval_C, Function.comp_apply, Fin.revPerm_apply, xOf,
      seq_succ_B, hp]

theorem prod_wB_eq_zero_B (la : SP) {ℓ : ℕ} {μ : Fin ℓ → ℕ} (T : Filling la.len ℓ μ)
    (hT : IsMSTP T)
    (hn : ¬ ∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u) :
    ∏ u, w_B la T u = 0 := by
  push Not at hn
  obtain ⟨⟨i, ⟨s, hs⟩⟩, hpr, hle⟩ := hn
  have kill : ∀ (t : ℕ) (ht : t < μ i), T.pr ⟨i, ⟨t, ht⟩⟩ = false →
      (la.toStrictPart.lam (T.r ⟨i, ⟨t, ht⟩⟩) : ℤ) - t = 0 → ∏ u, w_B la T u = 0 := by
    intro t ht hp hz
    apply Finset.prod_eq_zero (i := ⟨i, ⟨t, ht⟩⟩) (Finset.mem_univ _)
    have : la.toStrictPart.lam (T.r ⟨i, ⟨t, ht⟩⟩) = t := by omega
    simp only [w_B, hp, content, this]
    simp
  simp only [content] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hg : gval la.toStrictPart (rowOf T hT i) s < 0 := by
      rw [gval_rowOf la.toStrictPart T hT i s hs]
      exact hlt
    obtain ⟨t, hts, htp, htz⟩ := row_lemma la.toStrictPart (rowOf T hT i) s hs hg
    have ht : t < μ i := by omega
    rw [rowOf_primed T hT i t ht] at htp
    rw [gval_rowOf la.toStrictPart T hT i t ht] at htz
    exact kill t ht htp htz
  · exact kill s hs hpr heq

theorem zI_zero_B (q : ℕ) : zI 0 q = az (q + 1) := by
  rw [zI_eq_sub (Nat.zero_le q), az_one_B, sub_zero]

theorem sum_wB_soot_B (la μ : SP) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, ∏ u, w_B la T u = numB la μ := by
  unfold numB
  symm
  rw [← sum_subset (s₁ := SP.SOOTL la μ.parts) (filter_subset _ _)]
  · refine sum_congr rfl fun T hT => prod_congr rfl fun u _ => ?_
    simp only [SP.SOOTL, SOOT, mem_filter] at hT
    unfold w_B
    split_ifs with hp
    · rw [zI_zero_B, zI_zero_B]
    · have := hT.2 u (by simpa using hp)
      rw [zI_eq_sub (by omega)]
  · intro T hT hnot
    simp only [MSTP, mem_filter, mem_univ, true_and] at hT
    simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and, not_and] at hnot
    exact prod_wB_eq_zero_B la T hT (hnot hT)

theorem hooks_ne_zero_B (la : SP) : ∏ u ∈ SP.cells la, zS (SP.hookCells la u) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro u hu
  apply zS_ne_zero_B
  refine ⟨u, ?_⟩
  rw [SP.mem_hookCells_hr]
  exact ⟨(SP.mem_cells_hr la).mp hu, Or.inl ⟨rfl, le_refl _⟩⟩

/-- **Theorem B (thm:B).** Multivariate shifted Okounkov–Olshanski formula.
  Proof in the note: `ivanov_pieri_cited` + `ivanov_vanish_cited` + `ivanov_diag_cited` by induction,
  then `ppoly_symm` (from `eq_tab_charZero`), `row_lemma` and `prop_hooks`. -/
theorem theorem_B (la μ : SP) (h : μ.Subset la) :
    lhsB la μ = numB la μ / ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  have h1 := eval_P_B la _ μ h rfl
  rw [eval_rev_B, sum_wB_soot_B, Ha_seq_B, prop_hooks] at h1
  rw [h1, mul_div_cancel_left₀ _ (hooks_ne_zero_B la)]

/-- Every factor of the numerator of Theorem B is a nonzero sum of `z`'s (the reason the
  sum runs over `SOOT`). Stated as: no factor is `0`. -/
theorem numB_factor_ne_zero (la μ : SP) (T : Filling la.len μ.parts.length (fun i => μ.parts.get i))
    (hT : T ∈ SP.SOOTL la μ.parts) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    (if T.pr u then zI 0 (la.toStrictPart.lam (T.r u)) + zI 0 (content u)
      else zI (content u) (la.toStrictPart.lam (T.r u))) ≠ 0 := by
  simp only [SP.SOOTL, SOOT, mem_filter] at hT
  have hk := (T u).1.isLt
  have hpos := la.toStrictPart.pos (T.r u) (by simp only [Filling.r]; omega)
    (by simp only [Filling.r]; omega)
  split_ifs with hp
  · rw [zI_eq_B, zI_eq_B, ← map_add]
    apply ne_zero_of_eval_B
    simp only [map_add, map_sum, eval_X, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.sub_zero]
    norm_cast
    omega
  · have := hT.2 u (by simpa using hp)
    apply zI_ne_zero
    omega

end ShiftedOOF

#print axioms ShiftedOOF.theorem_B
#print axioms ShiftedOOF.numB_factor_ne_zero
