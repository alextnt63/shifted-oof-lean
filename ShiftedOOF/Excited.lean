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

/-! ## Cited input for the bridge: Ikeda–Naruse (type B) and Naruse–Okada (type D) -/

/-- The barred letters of the Grassmannian signed permutation `v` of `λ ⊆ (M, M-1, …, 1)`:
  `v(M+1-k) = \overline{M+1-λ_k}` for `k ≤ ℓ(λ)` [IN, Prop. 6, §8.4]. -/
def barredIN (la : SP) (M s : ℕ) : Prop := ∃ k, k < la.len ∧ s = M + 1 - la.part k

/-- `v(p)` for `1 ≤ p ≤ M - ℓ(λ)`: the `p`-th smallest unbarred letter (`v(1) < ⋯ < v(M-ℓ)` are
  the letters of `1, …, M` that are not barred). -/
noncomputable def vIN (la : SP) (M p : ℕ) : ℕ :=
  Nat.nth (fun s => 1 ≤ s ∧ ¬ barredIN la M s) (p - 1)

/-- The weight `2^{-δ_{IJ}} (ε_{v(M+J)} - ε_{v(M-I+1)})` of [IN, Thm 3(2)] at the cell
  `u = (row, content)`, i.e. `(I, J) = (u.1 + 1, u.1 + 1 + u.2)` in paper coordinates.
  Here `ε_{\bar k} = -ε_k`, `v(M+J) = \overline{v(M+1-J)}` and `v(M+1-I) = \overline{M+1-λ_I}`, so
  `-ε_{v(M-I+1)} = ε_{M+1-λ_I}`, and `ε_{v(M+J)}` is `ε_{M+1-λ_J}` for `J ≤ ℓ(λ)` and
  `-ε_{v(M+1-J)}` (an unbarred letter) for `J > ℓ(λ)`. -/
noncomputable def wtIN {K : Type*} [Field K] (la : SP) (M : ℕ) (ε : ℕ → K) (u : ℕ × ℕ) : K :=
  (if u.2 = 0 then 2⁻¹ else 1) *
    ((if u.1 + 1 + u.2 ≤ la.len then ε (M + 1 - la.part (u.1 + u.2))
      else -ε (vIN la M (M + 1 - (u.1 + 1 + u.2)))) + ε (M + 1 - la.part u.1))

/-- 📚 **Cited: Ikeda–Naruse, localization in type `B_M`.** T. Ikeda, H. Naruse, *Excited Young
  diagrams and equivariant Schubert calculus*, Trans. Amer. Math. Soc. 361 (2009), no. 10,
  5193–5221; arXiv:math/0703637. Theorem 3(2) (excited diagrams) and Theorem 4(2) (factorial
  `P`-functions) both compute the restriction `[X_w]|_v` for the maximal orthogonal
  Grassmannian of type `B_M`; comparing them gives, for strict `μ ⊆ λ ⊆ (M, M-1, …, 1)` with
  Grassmannian signed permutations `w ≤ v` [IN, Prop. 6],
  `P^{(M)}_μ(x_v | 0, ε_M, …, ε_2) = ∑_{C ∈ E^I_λ(μ)} ∏_{(i,j) ∈ C} 2^{-δ_{ij}} (ε_{v(M+j)} - ε_{v(M-i+1)})`.

  * `P^{(M)}_μ(x | a)` [IN, Def. 1] is Ivanov's `P_{μ;a}` in `M` variables (`Ppoly M`), with
    parameters `a = (0, ε_M, …, ε_2)`, i.e. `a_1 = 0`, `a_k = ε_{M+2-k}`;
  * `x_v = (ε_{M+1-λ_1}, …, ε_{M+1-λ_ℓ}, 0, …, 0)` [IN, §8.4];
  * the type I excited diagrams `E^I_λ(μ)` [IN, §6.3] are encoded by Konvalinka's arrays
    `EB la μ` (see the header of this file);
  * the weight is `wtIN`.

  Checked in exact arithmetic exactly in this form (all `|λ| ≤ 6`, `|μ| ≤ 4`,
  `M ∈ {λ_1, λ_1 + 1}`, random rational `ε`: 129 cases). -/
theorem ikedaNaruse_localization_cited {K : Type*} [Field K] [CharZero K] (la μ : SP)
    (h : μ.Subset la) (M : ℕ) (hM : la.part 0 ≤ M) (ε : ℕ → K) :
    MvPolynomial.eval (fun k : Fin M => if k.val < la.len then ε (M + 1 - la.part k) else 0)
        (Ppoly M μ.parts (fun k => if k ≤ 1 then 0 else ε (M + 2 - k))) =
      ∑ F ∈ EB la μ, ∏ u ∈ diagram F, wtIN la M ε u := by
  sorry

/-- The `d`-complete colouring of the shifted diagram [NO, Ex. 2.8], as a weight: a cell of
  content `c ≥ 1` has colour `c`; the diagonal cells have the two colours `0` and `0'`
  alternately (`0` in the rows that are odd in the paper's 1-based numbering). -/
def colNO {K : Type*} (a : ℕ → K) (a0 a0' : K) (v : ℕ × ℕ) : K :=
  if v.2 = 0 then (if Even v.1 then a0 else a0') else a v.2

/-- 📚 **Cited: Naruse–Okada, skew hook formula.** H. Naruse, S. Okada, *Skew hook formula for
  `d`-complete posets via equivariant `K`-theory*, Algebr. Comb. 2 (2019), no. 4, 541–571;
  arXiv:1802.09748, Corollary 5.4, for the shifted diagram of `λ` regarded as a `d`-complete
  poset `P` [NO, Ex. 2.8] and the order filter `F = μ`:
  `∑_{(q_1, …, q_{N-m})} ∏_k 1/(a(q_1) + ⋯ + a(q_k)) = ∑_{D ∈ E_P(F)} ∏_{v ∈ P ∖ D} 1/a⟨H_v⟩`,
  the left sum over the linear extensions of `λ/μ` listed from the minimal elements.

  * colours and their weights `a_c` are `colNO`;
  * a linear extension is `q_i = T^{-1}(N-m+1-i)` for `T ∈ SYT(λ/μ)`, so
    `{q_1, …, q_k} = T^{-1}[≥ N-m+1-k]` (labels are 0-based here, as in `lhsB`);
  * the hook `H_v` of [NO, Def. 2.6] is the shifted hook `SP.hookCells` [NO, Ex. 2.8];
  * the excited diagrams `E_P(F)` of [NO, Def. 3.1] are the type D excited diagrams, encoded
    by the arrays `ED la μ` (see the header of this file);
  * the identity of rational functions is stated at every point where no denominator
    vanishes.

  Checked in exact arithmetic exactly in this form (all `|λ| ≤ 7`, `|μ| ≤ 5`, random rational
  weights with `a_0 ≠ a_{0'}`: 119 cases). -/
theorem naruseOkada_skewHook_cited {K : Type*} [Field K] (la μ : SP) (h : μ.Subset la)
    (a : ℕ → K) (a0 a0' : K)
    (hne1 : ∀ T ∈ SP.SYT la μ, ∀ k < (SP.skewCells la μ).card,
      (∑ u : SP.skewCells la μ, if k ≤ (T u).val then colNO a a0 a0' u.1 else 0) ≠ 0)
    (hne2 : ∀ v ∈ SP.cells la, (∑ w ∈ SP.hookCells la v, colNO a a0 a0' w) ≠ 0) :
    ∑ T ∈ SP.SYT la μ, ∏ k ∈ range (SP.skewCells la μ).card,
        (∑ u : SP.skewCells la μ, if k ≤ (T u).val then colNO a a0 a0' u.1 else 0)⁻¹ =
      ∑ F ∈ ED la μ, ∏ v ∈ SP.cells la \ diagram F,
        (∑ w ∈ SP.hookCells la v, colNO a a0 a0' w)⁻¹ := by
  sorry

/-! ## Proof of the bridge -/

theorem diagram_subset_br {la μ : SP}
    {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len} (hF : F ∈ EB la μ) :
    diagram F ⊆ SP.cells la := by
  classical
  intro v hv
  simp only [EB, mem_filter, mem_univ, true_and] at hF
  simp only [diagram, mem_image, mem_univ, true_and] at hv
  obtain ⟨u, rfl⟩ := hv
  rw [SP.mem_cells_hr]
  exact hF.fits u

theorem part_le_zero_br (la : SP) {k : ℕ} (hk : k < la.len) : la.part k + k ≤ la.part 0 := by
  simpa using la.part_le_sub_hr (Nat.zero_le k) hk

/-- For a column `J > ℓ(λ)` the rows meeting it are the first `rowsMeeting la J` rows. -/
theorem rowsMeeting_iff_br (la : SP) (J : ℕ) (hJ : la.len < J) (k : ℕ) (hk : k < la.len) :
    k < rowsMeeting la J ↔ J ≤ k + la.part k := by
  unfold rowsMeeting
  set S := (range la.len).filter fun k => k + 1 ≤ J ∧ J ≤ k + la.part k with hS
  have hmem : ∀ k, k ∈ S ↔ k < la.len ∧ J ≤ k + la.part k := by
    intro k
    simp only [hS, mem_filter, mem_range]
    constructor <;> intro h <;> omega
  have hdown : ∀ k ∈ S, ∀ k', k' < k → k' ∈ S := by
    intro k hk k' hlt
    rw [hmem] at hk ⊢
    have := la.part_le_sub_hr (i := k') (j := k) hlt.le hk.1
    omega
  have hsub : range S.card ⊆ S := by
    intro k hk
    rw [mem_range] at hk
    by_contra hn
    have hS' : S ⊆ range k := by
      intro s hs
      rw [mem_range]
      by_contra hge
      rcases Nat.lt_or_ge k s with h1 | h1
      · exact hn (hdown s hs k h1)
      · have : s = k := by omega
        subst this
        exact hn hs
    have := card_le_card hS'
    rw [card_range] at this
    omega
  have heq : range S.card = S := eq_of_subset_of_card_le hsub (by rw [card_range])
  rw [← mem_range, heq, hmem]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

theorem rowsMeeting_le_br (la : SP) (J : ℕ) : rowsMeeting la J ≤ la.len := by
  unfold rowsMeeting
  have := card_filter_le (range la.len) (fun k => k + 1 ≤ J ∧ J ≤ k + la.part k)
  rwa [card_range] at this

open Classical in
/-- For `J > ℓ(λ)`: `v(M+1-J) = M+1-J+r`, `r` the number of rows meeting column `J`. -/
theorem vIN_eq_br (la : SP) (M J : ℕ) (hM : la.part 0 ≤ M) (hJ : la.len < J) (hJM : J ≤ M) :
    vIN la M (M + 1 - J) = M + 1 - J + rowsMeeting la J := by
  have hrl := rowsMeeting_le_br la J
  have hiff := rowsMeeting_iff_br la J hJ
  have hpM : ∀ k, k < la.len → la.part k ≤ M := fun k hk => by
    have := part_le_zero_br la hk
    omega
  have hpos : ∀ k, k < la.len → 0 < la.part k := fun k hk => la.part_pos_hr hk
  generalize rowsMeeting la J = r at hrl hiff ⊢
  have hbar : ∀ s, s ≤ M + 1 - J + r →
      (barredIN la M s ↔ ∃ k, k < r ∧ s = M + 1 - la.part k) := by
    intro s hs
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      by_contra hkr
      have h1 := (hiff k hk).not.mp hkr
      have := hpM k hk
      omega
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by omega, rfl⟩
  have hp0 : 1 ≤ M + 1 - J + r ∧ ¬ barredIN la M (M + 1 - J + r) := by
    refine ⟨by omega, fun hb => ?_⟩
    obtain ⟨k, hk, he⟩ := (hbar _ le_rfl).mp hb
    have h1 := (hiff k (by omega)).mp hk
    have := hpM k (by omega)
    omega
  have hcount : Nat.count (fun s => 1 ≤ s ∧ ¬ barredIN la M s) (M + 1 - J + r) = M - J := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (range (M + 1 - J + r)).filter (fun s => 1 ≤ s ∧ ¬ barredIN la M s) =
        Ico 1 (M + 1 - J + r) \ (range r).image (fun k => M + 1 - la.part k) := by
      ext s
      simp only [mem_filter, mem_range, mem_sdiff, mem_Ico, mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h2, h1⟩, ?_⟩
        rintro ⟨k, hk, rfl⟩
        exact h3 ((hbar _ h1.le).mpr ⟨k, hk, rfl⟩)
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h2, h1, fun hb => h3 ?_⟩
        obtain ⟨k, hk, he⟩ := (hbar s h2.le).mp hb
        exact ⟨k, hk, he.symm⟩
    rw [hset, card_sdiff_of_subset, Nat.card_Ico, card_image_of_injOn, card_range]
    · omega
    · intro k1 h1 k2 h2 he
      simp only [coe_range, Set.mem_Iio] at h1 h2
      simp only at he
      by_contra hne
      have a1 := hpM k1 (by omega)
      have a2 := hpM k2 (by omega)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := la.part_lt_hr hlt (by omega)
        omega
      · have := la.part_lt_hr hlt (by omega)
        omega
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
      rw [mem_range] at hk
      rw [mem_Ico]
      have h1 := (hiff k (by omega)).mp hk
      have := hpM k (by omega)
      have := hpos k (by omega)
      omega
  unfold vIN
  rw [show M + 1 - J - 1 = M - J by omega, ← hcount]
  exact Nat.nth_count hp0

/-- With `ε_s = a_{M+2-s}` the Ikeda–Naruse weight of a cell of `λ` is `h^B`. -/
theorem wtIN_eq_hB_br (la : SP) (u : ℕ × ℕ) (hu : u ∈ SP.cells la) :
    wtIN la (la.part 0) (fun s => seq_B (la.part 0 + 2 - s)) u = hB la u := by
  obtain ⟨i, t⟩ := u
  rw [SP.mem_cells_hr] at hu
  simp only at hu
  obtain ⟨hi, ht⟩ := hu
  have hpM : ∀ k, k < la.len → la.part k ≤ la.part 0 := fun k hk => by
    have := part_le_zero_br la hk
    omega
  have hε : ∀ k, k < la.len →
      seq_B (la.part 0 + 2 - (la.part 0 + 1 - la.part k)) = az (la.part k + 1) := by
    intro k hk
    have := hpM k hk
    rw [show la.part 0 + 2 - (la.part 0 + 1 - la.part k) = la.part k + 1 by omega, seq_succ_B]
  unfold wtIN hB
  simp only [Nat.add_sub_cancel]
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : i + 1 + 0 ≤ la.len := by omega
    simp only [h1, ↓reduceIte, Nat.add_zero, hε i hi]
    rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  · by_cases hJ : i + 1 + t ≤ la.len
    · simp only [ht0, hJ, ↓reduceIte, one_mul, hε i hi, hε (i + t) (by omega)]
      rw [show i + 1 + t - 1 = i + t by omega]
      ring
    · have hJM : i + 1 + t ≤ la.part 0 := by
        have := part_le_zero_br la hi
        omega
      have hir := (rowsMeeting_iff_br la (i + 1 + t) (by omega) i hi).mpr (by omega)
      have hrl := rowsMeeting_le_br la (i + 1 + t)
      simp only [ht0, hJ, ↓reduceIte, one_mul, hε i hi,
        vIN_eq_br la (la.part 0) (i + 1 + t) le_rfl (by omega) hJM]
      rw [show la.part 0 + 2 - (la.part 0 + 1 - (i + 1 + t) + rowsMeeting la (i + 1 + t)) =
        i + 1 + t - rowsMeeting la (i + 1 + t) + 1 by omega, seq_succ_B, zI_eq_sub (by omega)]
      ring

theorem len_le_part_zero_br (la : SP) : la.len ≤ la.part 0 := by
  rcases Nat.eq_zero_or_pos la.len with h | h
  · omega
  · have := part_le_zero_br la (k := la.len - 1) (by omega)
    have := la.part_pos_hr (k := la.len - 1) (by omega)
    omega

/-- **Type B bridge**: `∑_{E^B} ∏ h^B = P_{μ;a}(x(λ))`, the numerator of Theorem B.
  From `ikedaNaruse_localization_cited`, stability, and the proof of Theorem B. -/
theorem typeB_br (la μ : SP) (h : μ.Subset la) :
    ∑ F ∈ EB la μ, ∏ u ∈ diagram F, hB la u = numB la μ := by
  have hcit := ikedaNaruse_localization_cited la μ h (la.part 0) le_rfl
    (fun s => seq_B (la.part 0 + 2 - s))
  have hR : ∑ F ∈ EB la μ, ∏ u ∈ diagram F,
      wtIN la (la.part 0) (fun s => seq_B (la.part 0 + 2 - s)) u =
      ∑ F ∈ EB la μ, ∏ u ∈ diagram F, hB la u :=
    sum_congr rfl fun F hF => prod_congr rfl fun u hu =>
      wtIN_eq_hB_br la u (diagram_subset_br hF hu)
  have hμM : ∀ p ∈ μ.parts, p ≤ la.part 0 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have h1 := h.2 k
    rw [μ.part_eq_getElem_hr hk] at h1
    rcases Nat.lt_or_ge k la.len with h2 | h2
    · have := part_le_zero_br la h2
      omega
    · have := la.part_eq_zero_hr h2
      have := μ.pos _ (List.getElem_mem hk)
      omega
  have hP : Ppoly (la.part 0) μ.parts
      (fun k => if k ≤ 1 then 0 else seq_B (la.part 0 + 2 - (la.part 0 + 2 - k))) =
      Ppoly (la.part 0) μ.parts seq_B := by
    refine Ppoly_congr _ _ _ _ (la.part 0) hμM fun k h1 h2 => ?_
    by_cases hk : k ≤ 1
    · have : k = 1 := by omega
      subst this
      rw [if_pos hk, seq_one_B]
    · simp only [hk, ↓reduceIte]
      congr 1
      omega
  have hx : (fun k : Fin (la.part 0) =>
      if k.val < la.len then seq_B (la.part 0 + 2 - (la.part 0 + 1 - la.part k)) else 0) =
      fun k : Fin (la.part 0) => if hk : k.val < la.len then xOf la seq_B ⟨k.val, hk⟩ else 0 := by
    funext k
    by_cases hk : k.val < la.len
    · have := part_le_zero_br la hk
      simp only [hk, ↓reduceIte, ↓reduceDIte, xOf]
      congr 1
      omega
    · simp only [hk, ↓reduceIte, ↓reduceDIte]
  rw [hP, hx, ppoly_stable la.len (la.part 0) (len_le_part_zero_br la) μ seq_B seq_one_B,
    eval_rev_B, sum_wB_soot_B, hR] at hcit
  exact hcit.symm

/-- The marked order of a type B array is weakly increasing along a row, over any distance. -/
theorem IsBArray.row_le_br {la μ : SP}
    {F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len} (hF : IsBArray la μ F)
    (i : Fin μ.parts.length) (t t' : ℕ) (ht' : t' < μ.parts.get i) (h : t ≤ t') :
    F ⟨i, ⟨t, by beta_reduce; omega⟩⟩ ≤ F ⟨i, ⟨t', ht'⟩⟩ := by
  induction t' with
  | zero =>
    have : t = 0 := by omega
    subst this
    exact le_refl _
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h1 | h1
    · exact le_trans (ih (by omega) (by omega)) (hF.row_mono i s ht')
    · have : t = s + 1 := by omega
      subst this
      exact le_refl _

/-- For `μ = λ` the only type B array is `0`. -/
theorem EB_self_zero_br (la : SP)
    (F : Cell la.parts.length (fun i => la.parts.get i) → Fin la.len) (hF : F ∈ EB la la)
    (u : Cell la.parts.length (fun i => la.parts.get i)) : (F u).val = 0 := by
  classical
  simp only [EB, mem_filter, mem_univ, true_and] at hF
  obtain ⟨i, ⟨t, ht⟩⟩ := u
  have hil : i.val < la.len := i.isLt
  have hget : la.parts.get i = la.part i.val := by
    rw [la.part_eq_getElem_hr hil]
    rfl
  have hlast : la.parts.get i - 1 < la.parts.get i := by
    have : t < la.parts.get i := ht
    omega
  have h1 := hF.row_le_br i t (la.parts.get i - 1) hlast (by have : t < la.parts.get i := ht; omega)
  have h2 := hF.fits ⟨i, ⟨la.parts.get i - 1, hlast⟩⟩
  simp only at h2
  have h3 : (F ⟨i, ⟨la.parts.get i - 1, hlast⟩⟩).val = 0 := by
    by_contra hne
    have := la.part_lt_hr (i := i.val) (j := i.val + (F ⟨i, ⟨la.parts.get i - 1, hlast⟩⟩).val)
      (by omega) h2.1
    omega
  have h4 : (F ⟨i, ⟨t, ht⟩⟩).val ≤ (F ⟨i, ⟨la.parts.get i - 1, hlast⟩⟩).val := h1
  omega

theorem diagram_self_br (la : SP)
    (F : Cell la.parts.length (fun i => la.parts.get i) → Fin la.len) (hF : F ∈ EB la la) :
    diagram F = SP.cells la := by
  classical
  ext v
  simp only [diagram, mem_image, mem_univ, true_and, SP.mem_cells_hr]
  constructor
  · rintro ⟨u, rfl⟩
    have h0 := EB_self_zero_br la F hF u
    have hget : la.parts.get u.1 = la.part u.1.val := by
      rw [la.part_eq_getElem_hr u.1.isLt]
      rfl
    have : u.2.val < la.parts.get u.1 := u.2.isLt
    simp only [h0, Nat.add_zero]
    exact ⟨u.1.isLt, by omega⟩
  · rintro ⟨h1, h2⟩
    have hget : la.parts.get ⟨v.1, h1⟩ = la.part v.1 := by
      rw [la.part_eq_getElem_hr h1]
      rfl
    refine ⟨⟨⟨v.1, h1⟩, ⟨v.2, by beta_reduce; omega⟩⟩, ?_⟩
    have h0 := EB_self_zero_br la F hF ⟨⟨v.1, h1⟩, ⟨v.2, by beta_reduce; omega⟩⟩
    simp only [h0, Nat.add_zero]

theorem EB_self_card_br (la : SP) : (EB la la).card = 1 := by
  classical
  rw [card_eq_one]
  refine ⟨fun u => ⟨0, lt_of_le_of_lt (Nat.zero_le _) u.1.isLt⟩, ?_⟩
  ext F
  simp only [mem_singleton]
  constructor
  · intro hF
    funext u
    exact Fin.ext (EB_self_zero_br la F hF u)
  · rintro rfl
    simp only [EB, mem_filter, mem_univ, true_and]
    refine ⟨fun i t h => le_refl _, fun i i' t t' ht ht' _ _ => le_refl _, fun u => ?_⟩
    have hget : la.parts.get u.1 = la.part u.1.val := by
      rw [la.part_eq_getElem_hr u.1.isLt]
      rfl
    have : u.2.val < la.parts.get u.1 := u.2.isLt
    simp only [Nat.add_zero]
    exact ⟨u.1.isLt, by omega⟩

theorem numB_self_br (la : SP) : numB la la = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
  have h0 : SP.skewCells la la = ∅ := by
    unfold SP.skewCells
    rw [filter_eq_empty_iff]
    intro u hu
    rw [SP.mem_cells_hr] at hu
    omega
  have h1 := theorem_B la la ⟨le_rfl, fun _ => le_rfl⟩
  rw [lhsB_empty_B la la h0, eq_div_iff (hooks_ne_zero_B la), one_mul] at h1
  exact h1.symm

/-- **Type D bridge**: `∑_{E^D} ∏ z(H_u)` is the numerator of Theorem B.
  From `naruseOkada_skewHook_cited` (with `a_0 = a_{0'} = z_0`) and Theorem B. -/
theorem typeD_br (la μ : SP) (h : μ.Subset la) :
    ∑ F ∈ ED la μ, ∏ u ∈ diagram F, zS (SP.hookCells la u) = numB la μ := by
  classical
  have hcol : ∀ v : ℕ × ℕ, colNO z (z 0) (z 0) v = z v.2 := by
    intro v
    unfold colNO
    by_cases h0 : v.2 = 0
    · simp [h0]
    · simp [h0]
  have hhook : ∀ v ∈ SP.cells la, zS (SP.hookCells la v) ≠ 0 := by
    intro v hv
    apply zS_ne_zero_B
    refine ⟨v, ?_⟩
    rw [SP.mem_hookCells_hr]
    exact ⟨(SP.mem_cells_hr la).mp hv, Or.inl ⟨rfl, le_refl _⟩⟩
  have hcit := naruseOkada_skewHook_cited (K := ZField) la μ h z (z 0) (z 0) (by
    intro T hT k hk
    simp only [hcol]
    simp only [SP.SYT, mem_filter, mem_univ, true_and] at hT
    obtain ⟨u0, hu0⟩ := hT.1.2 ⟨k, hk⟩
    have hz : (∑ u : SP.skewCells la μ, if k ≤ (T u).val then z u.1.2 else 0) =
        algebraMap (MvPolynomial ℕ ℚ) ZField
          (∑ u : SP.skewCells la μ, if k ≤ (T u).val then MvPolynomial.X u.1.2 else 0) := by
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · rfl
      · rw [map_zero]
    rw [hz]
    apply ne_zero_of_eval_B
    rw [map_sum]
    have hpos : (0 : ℚ) < ∑ u : SP.skewCells la μ,
        MvPolynomial.eval (fun _ => (1 : ℚ))
          (if k ≤ (T u).val then MvPolynomial.X u.1.2 else 0) := by
      refine sum_pos' (fun u _ => ?_) ⟨u0, mem_univ _, ?_⟩
      · split_ifs <;> simp
      · simp [hu0]
    exact hpos.ne')
    (by
      intro v hv
      simp only [hcol]
      exact hhook v hv)
  simp only [hcol] at hcit
  have hL : lhsB la μ = ∑ F ∈ ED la μ, ∏ v ∈ SP.cells la \ diagram F,
      (zS (SP.hookCells la v))⁻¹ := hcit
  have hterm : ∀ F ∈ ED la μ, ∏ v ∈ SP.cells la \ diagram F, (zS (SP.hookCells la v))⁻¹ =
      (∏ u ∈ diagram F, zS (SP.hookCells la u)) / ∏ u ∈ SP.cells la, zS (SP.hookCells la u) := by
    intro F hF
    have hsub : diagram F ⊆ SP.cells la := diagram_subset_br (mem_of_mem_filter _ hF)
    have hne : ∏ v ∈ SP.cells la \ diagram F, zS (SP.hookCells la v) ≠ 0 := by
      rw [prod_ne_zero_iff]
      exact fun v hv => hhook v (mem_sdiff.mp hv).1
    rw [prod_inv_distrib, eq_div_iff (hooks_ne_zero_B la), ← prod_sdiff hsub,
      inv_mul_cancel_left₀ hne]
  rw [sum_congr rfl hterm, ← sum_div, theorem_B la μ h] at hL
  exact ((div_left_inj₀ (hooks_ne_zero_B la)).mp hL).symm

/-- **Theorem 21 (thm:bridge).** Bridges to types B and D. As in the note: type B from the
  localization formulas of Ikeda–Naruse [IN, Thms 3(2), 4(2)]
  (`ikedaNaruse_localization_cited`) and stability, type D from the skew hook formula of
  Naruse–Okada [NO, Cor. 5.4] (`naruseOkada_skewHook_cited`), both with `theorem_B`. -/
theorem thm_bridge (la μ : SP) (h : μ.Subset la) :
    ∏ u ∈ SP.cells la, hB la u = ∏ u ∈ SP.cells la, zS (SP.hookCells la u) ∧
      ∑ F ∈ EB la μ, ∏ u ∈ diagram F, hB la u = numB la μ ∧
      ∑ F ∈ ED la μ, ∏ u ∈ diagram F, zS (SP.hookCells la u) = numB la μ := by
  refine ⟨?_, typeB_br la μ h, typeD_br la μ h⟩
  have h1 := typeB_br la la ⟨le_rfl, fun _ => le_rfl⟩
  rw [sum_congr rfl (fun F hF => by rw [diagram_self_br la F hF]), sum_const, EB_self_card_br,
    one_smul, numB_self_br] at h1
  exact h1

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
