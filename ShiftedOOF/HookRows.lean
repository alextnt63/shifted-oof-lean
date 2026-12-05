import ShiftedOOF.Basic

set_option linter.style.header false

/-!
# Helper lemmas for Lemma (hookrows) and Proposition (prop:hooks)

Shifted hooks row by row (`claims_AB.tex`, `lem:hookrows`). Rows are 0-based; the hook of
`(i, t)` has paper column `J = i + 1 + t`. It is bent iff `J < ℓ(λ)`.
-/

namespace ShiftedOOF
namespace SP

open Finset

variable (la : SP)

theorem part_eq_zero_hr {k : ℕ} (hk : la.len ≤ k) : la.part k = 0 := by
  unfold part len at *
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

theorem part_eq_getElem_hr {k : ℕ} (hk : k < la.len) : la.part k = la.parts[k]'hk := by
  simp [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem part_lt_hr {i j : ℕ} (hij : i < j) (hj : j < la.len) : la.part j < la.part i := by
  rw [la.part_eq_getElem_hr hj, la.part_eq_getElem_hr (by omega)]
  exact getElem_lt hij hj

theorem part_pos_hr {k : ℕ} (hk : k < la.len) : 0 < la.part k := by
  rw [la.part_eq_getElem_hr hk]
  exact la.pos _ (List.getElem_mem _)

theorem part_add_le_hr {i d : ℕ} (hj : i + d < la.len) : la.part (i + d) + d ≤ la.part i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := la.part_lt_hr (i := i + d) (j := i + (d + 1)) (by omega) hj
    omega

theorem part_le_sub_hr {i j : ℕ} (hij : i ≤ j) (hj : j < la.len) :
    la.part j + (j - i) ≤ la.part i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa using la.part_add_le_hr hj

theorem mem_cells_hr {v : ℕ × ℕ} : v ∈ la.cells ↔ v.1 < la.len ∧ v.2 < la.part v.1 := by
  unfold cells
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    have := la.part_le_sub_hr (Nat.zero_le v.1) h1
    exact ⟨⟨h1, by omega⟩, h3⟩

theorem mem_hookCells_hr {u v : ℕ × ℕ} : v ∈ la.hookCells u ↔
    (v.1 < la.len ∧ v.2 < la.part v.1) ∧
      ((v.1 = u.1 ∧ u.2 ≤ v.2) ∨ (u.1 < v.1 ∧ v.1 + 1 + v.2 = u.1 + 1 + u.2) ∨
        (u.1 + 1 + u.2 ≤ la.len ∧ v.1 = u.1 + 1 + u.2)) := by
  simp only [hookCells, mem_filter, mem_cells_hr]

/-- A finite set of naturals below `P`, closed upwards inside `[0, P)`, is `[P - #S, P)`. -/
theorem eq_Ico_of_upClosed_hr (S : Finset ℕ) (P : ℕ) (hne : S.Nonempty) (hlt : ∀ s ∈ S, s < P)
    (hup : ∀ s ∈ S, ∀ s', s ≤ s' → s' < P → s' ∈ S) : S = Ico (P - S.card) P := by
  have hm : S.min' hne ∈ S := S.min'_mem hne
  have hS : S = Ico (S.min' hne) P := by
    ext s
    simp only [mem_Ico]
    constructor
    · intro hs
      exact ⟨S.min'_le s hs, hlt s hs⟩
    · rintro ⟨h1, h2⟩
      exact hup _ hm s h1 h2
  generalize S.min' hne = m at hS
  subst hS
  have := nonempty_Ico.mp hne
  rw [Nat.card_Ico]
  congr 1
  omega

/-! ## Bent hooks: Lemma (hookrows)(a) -/

theorem hook_contents_bent {i t : ℕ} (ht : t < la.part i) (hJ : i + 1 + t < la.len) :
    (la.hookCells (i, t)).val.map (fun v => v.2) =
      (range (la.part i)).val + (range (la.part (i + 1 + t))).val := by
  set H := la.hookCells (i, t) with hH
  have hsplit : H.val = (H.filter (fun v => v.1 < i + 1 + t)).val +
      (H.filter (fun v => ¬ v.1 < i + 1 + t)).val := by
    simp only [Finset.filter_val]
    exact (Multiset.filter_add_not _ _).symm
  have inj1 : Set.InjOn (fun v : ℕ × ℕ => v.2) ↑(H.filter (fun v => v.1 < i + 1 + t)) := by
    intro v hv w hw hvw
    rw [Finset.mem_coe, mem_filter, hH, mem_hookCells_hr] at hv hw
    simp only at hvw
    exact Prod.ext (by omega) hvw
  have inj2 : Set.InjOn (fun v : ℕ × ℕ => v.2) ↑(H.filter (fun v => ¬ v.1 < i + 1 + t)) := by
    intro v hv w hw hvw
    rw [Finset.mem_coe, mem_filter, hH, mem_hookCells_hr] at hv hw
    simp only at hvw
    exact Prod.ext (by omega) hvw
  have hpJ := la.part_pos_hr hJ
  have e1 : (H.filter (fun v => v.1 < i + 1 + t)).image (fun v => v.2) = range (la.part i) := by
    ext s
    simp only [mem_image, mem_filter, hH, mem_hookCells_hr, mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩
      rcases h3 with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, rfl⟩
      · exact h2
      · omega
      · omega
    · intro hs
      by_cases hts : t ≤ s
      · exact ⟨i, s, ⟨⟨⟨by omega, hs⟩, Or.inl ⟨rfl, hts⟩⟩, by omega⟩, rfl⟩
      · have := la.part_le_sub_hr (i := i + t - s) (j := i + 1 + t) (by omega) hJ
        exact ⟨i + t - s, s, ⟨⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩,
          by omega⟩, rfl⟩
  have e2 : (H.filter (fun v => ¬ v.1 < i + 1 + t)).image (fun v => v.2) =
      range (la.part (i + 1 + t)) := by
    ext s
    simp only [mem_image, mem_filter, hH, mem_hookCells_hr, mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩
      rcases h3 with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, rfl⟩
      · omega
      · omega
      · exact h2
    · intro hs
      exact ⟨i + 1 + t, s, ⟨⟨⟨hJ, hs⟩, Or.inr (Or.inr ⟨hJ.le, rfl⟩)⟩, by omega⟩, rfl⟩
  rw [hsplit, Multiset.map_add, ← Finset.image_val_of_injOn inj1,
    ← Finset.image_val_of_injOn inj2, e1, e2]

/-! ## Unbent hooks: Lemma (hookrows)(b) -/

theorem hook_contents_unbent {i t : ℕ} (hi : i < la.len) (ht : t < la.part i)
    (hJ : la.len ≤ i + 1 + t) :
    (la.hookCells (i, t)).val.map (fun v => v.2) =
      (Ico (la.part i - (la.hookCells (i, t)).card) (la.part i)).val := by
  set H := la.hookCells (i, t) with hH
  have inj : Set.InjOn (fun v : ℕ × ℕ => v.2) ↑H := by
    intro v hv w hw hvw
    rw [Finset.mem_coe, hH, mem_hookCells_hr] at hv hw
    simp only at hvw
    exact Prod.ext (by omega) hvw
  have hcard : (H.image (fun v => v.2)).card = H.card := card_image_of_injOn inj
  have hI := eq_Ico_of_upClosed_hr (H.image (fun v => v.2)) (la.part i)
    ⟨t, mem_image.mpr ⟨(i, t), by rw [hH, mem_hookCells_hr]; simp [hi, ht], rfl⟩⟩
    (by
      intro s hs
      simp only [mem_image, hH, mem_hookCells_hr, Prod.exists] at hs
      obtain ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hs
      rcases h3 with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact h2
      · omega
      · omega)
    (by
      intro s hs s' hss' hs'
      simp only [mem_image, hH, mem_hookCells_hr, Prod.exists] at hs ⊢
      obtain ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hs
      by_cases hts : t ≤ s'
      · exact ⟨i, s', ⟨⟨hi, hs'⟩, Or.inl ⟨rfl, hts⟩⟩, rfl⟩
      · rcases h3 with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        · omega
        · have := la.part_le_sub_hr (i := i + t - s') (j := a) (by omega) h1
          exact ⟨i + t - s', s', ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩,
            rfl⟩
        · omega)
  rw [← Finset.image_val_of_injOn inj, hI, hcard]

/-! ## Lengths of the unbent hooks: Lemma (hookrows)(b), second part -/

/-- The number of leg cells of the unbent hook of `(i, t)`. -/
def legCount (i t : ℕ) : ℕ :=
  ((Ioo i la.len).filter fun k => i + 1 + t ≤ k + la.part k).card

/-- The hook length `λ_i - t + #leg` of an unbent hook. -/
def hookLenU (i t : ℕ) : ℕ := la.part i - t + la.legCount i t

theorem hook_card_unbent {i t : ℕ} (hi : i < la.len) (ht : t < la.part i)
    (hJ : la.len ≤ i + 1 + t) : (la.hookCells (i, t)).card = la.hookLenU i t := by
  set H := la.hookCells (i, t) with hH
  rw [← card_filter_add_card_filter_not (s := H) (fun v : ℕ × ℕ => v.1 = i)]
  have e1 : H.filter (fun v => v.1 = i) = {i} ×ˢ Ico t (la.part i) := by
    ext ⟨a, b⟩
    simp only [mem_filter, hH, mem_hookCells_hr, mem_product, mem_singleton, mem_Ico]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
      omega
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨⟨hi, h2⟩, Or.inl ⟨rfl, h1⟩⟩, rfl⟩
  have e2 : H.filter (fun v => ¬ v.1 = i) =
      ((Ioo i la.len).filter fun k => i + 1 + t ≤ k + la.part k).image
        (fun k => (k, i + t - k)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, hH, mem_hookCells_hr, mem_image, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨a, ⟨⟨by omega, h1⟩, by omega⟩, rfl, by omega⟩
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hk3⟩, rfl, rfl⟩
      exact ⟨⟨⟨hk2, by omega⟩, Or.inr (Or.inl ⟨hk1, by omega⟩)⟩, by omega⟩
  rw [e1, e2, card_product, card_singleton, Nat.card_Ico, one_mul,
    card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1)]
  rfl

theorem legCount_le (i t : ℕ) (hJ : la.len ≤ i + 1 + t) : la.legCount i t ≤ t := by
  unfold legCount
  have := card_le_card (filter_subset (fun k => i + 1 + t ≤ k + la.part k) (Ioo i la.len))
  rw [Nat.card_Ioo] at this
  omega

theorem legCount_anti (i : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    la.legCount i t₂ ≤ la.legCount i t₁ := by
  unfold legCount
  apply card_le_card
  intro k hk
  simp only [mem_filter] at hk ⊢
  exact ⟨hk.1, by omega⟩

/-- The unbent hook lengths in row `i` avoid `λ_i - λ_k`, `k > i`. -/
theorem hookLenU_ne {i t k : ℕ} (hJ : la.len ≤ i + 1 + t) (ht : t < la.part i)
    (hik : i < k) (hk : k < la.len) : la.hookLenU i t ≠ la.part i - la.part k := by
  have hpk := la.part_lt_hr hik hk
  have hL := la.legCount_le i t hJ
  unfold hookLenU
  intro heq
  by_cases hc : i + 1 + t ≤ k + la.part k
  · -- all rows `i < k' ≤ k` belong to the leg
    have hsub : Ioc i k ⊆ (Ioo i la.len).filter fun k' => i + 1 + t ≤ k' + la.part k' := by
      intro k' hk'
      rw [mem_Ioc] at hk'
      have := la.part_le_sub_hr hk'.2 hk
      simp only [mem_filter, mem_Ioo]
      exact ⟨⟨hk'.1, by omega⟩, by omega⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    unfold legCount at heq hL
    omega
  · -- the leg is contained in the rows `i < k' < k`
    have hsub : ((Ioo i la.len).filter fun k' => i + 1 + t ≤ k' + la.part k') ⊆ Ioo i k := by
      intro k' hk'
      simp only [mem_filter, mem_Ioo] at hk'
      rw [mem_Ioo]
      refine ⟨hk'.1.1, ?_⟩
      by_contra hkk
      have := la.part_le_sub_hr (not_lt.mp hkk) hk'.1.2
      omega
    have := card_le_card hsub
    rw [Nat.card_Ioo] at this
    unfold legCount at heq hL
    omega

/-- The domain of unbent hooks in row `i`. -/
def unbentDom (i : ℕ) : Finset ℕ := (range (la.part i)).filter fun t' => la.len ≤ i + 1 + t'

open Classical in
/-- The set `{1, …, λ_i} \ {λ_i - λ_k : k > i}`. -/
noncomputable def unbentLens (i : ℕ) : Finset ℕ :=
  (Icc 1 (la.part i)).filter fun h => ∀ k, i < k → k < la.len → h ≠ la.part i - la.part k

theorem sub_part_injOn (i : ℕ) :
    Set.InjOn (fun k => la.part i - la.part k) ↑(Ioo i la.len) := by
  intro k₁ h₁ k₂ h₂ heq
  rw [Finset.mem_coe, mem_Ioo] at h₁ h₂
  simp only at heq
  have := la.part_lt_hr h₁.1 h₁.2
  have := la.part_lt_hr h₂.1 h₂.2
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · have := la.part_lt_hr h h₂.2
    omega
  · exact h
  · have := la.part_lt_hr h h₁.2
    omega

open Classical in
/-- The complement of `unbentLens` in `{1, …, λ_i}` is `{λ_i - λ_k : k > i}`. -/
theorem unbentLens_compl (i : ℕ) :
    (Icc 1 (la.part i)).filter (fun h => ¬ ∀ k, i < k → k < la.len → h ≠ la.part i - la.part k) =
      (Ioo i la.len).image (fun k => la.part i - la.part k) := by
  ext h
  simp only [mem_filter, mem_Icc, mem_image, mem_Ioo, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨-, k, hik, hk, rfl⟩
    exact ⟨k, ⟨hik, hk⟩, rfl⟩
  · rintro ⟨k, ⟨hik, hk⟩, rfl⟩
    have := la.part_lt_hr hik hk
    have := la.part_pos_hr hk
    exact ⟨⟨by omega, by omega⟩, k, hik, hk, rfl⟩

theorem hookLenU_injOn (i : ℕ) : Set.InjOn (la.hookLenU i) ↑(la.unbentDom i) := by
  have key : ∀ t₁ ∈ la.unbentDom i, ∀ t₂ ∈ la.unbentDom i, t₁ < t₂ →
      la.hookLenU i t₂ < la.hookLenU i t₁ := by
    intro t₁ h₁ t₂ h₂ h12
    simp only [unbentDom, mem_filter, mem_range] at h₁ h₂
    have := la.legCount_anti i h12.le
    unfold hookLenU
    omega
  intro t₁ h₁ t₂ h₂ heq
  rw [Finset.mem_coe] at h₁ h₂
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd heq (key t₁ h₁ t₂ h₂ h).ne'
  · exact h
  · exact absurd heq (key t₂ h₂ t₁ h₁ h).ne

theorem image_hookLenU {i : ℕ} (hi : i < la.len) :
    (la.unbentDom i).image (la.hookLenU i) = la.unbentLens i := by
  have hsub : (la.unbentDom i).image (la.hookLenU i) ⊆ la.unbentLens i := by
    intro h hh
    simp only [mem_image, unbentDom, mem_filter, mem_range] at hh
    obtain ⟨t, ⟨ht, hJ⟩, rfl⟩ := hh
    have := la.legCount_le i t hJ
    simp only [unbentLens, mem_filter, mem_Icc]
    refine ⟨⟨by unfold hookLenU; omega, by unfold hookLenU; omega⟩, ?_⟩
    intro k hik hk
    exact la.hookLenU_ne hJ ht hik hk
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injOn (la.hookLenU_injOn i)]
  have hdom : la.unbentDom i = Ico (la.len - 1 - i) (la.part i) := by
    ext t
    simp only [unbentDom, mem_filter, mem_range, mem_Ico]
    omega
  rw [hdom, Nat.card_Ico]
  -- `unbentLens ⊆ Icc 1 λ_i \ D` with `#D = ℓ - 1 - i`
  set D := (Ioo i la.len).image fun k => la.part i - la.part k
  have hD : D ⊆ Icc 1 (la.part i) := by
    intro h hh
    simp only [D, mem_image, mem_Ioo] at hh
    obtain ⟨k, ⟨hik, hk⟩, rfl⟩ := hh
    have := la.part_lt_hr hik hk
    have := la.part_pos_hr hk
    rw [mem_Icc]
    omega
  have hDcard : D.card = la.len - i - 1 := by
    rw [card_image_of_injOn (la.sub_part_injOn i), Nat.card_Ioo]
  have hsub2 : la.unbentLens i ⊆ Icc 1 (la.part i) \ D := by
    intro h hh
    simp only [unbentLens, mem_filter] at hh
    rw [mem_sdiff]
    refine ⟨hh.1, ?_⟩
    simp only [D, mem_image, mem_Ioo, not_exists, not_and]
    intro k hik hk
    exact hh.2 k hik.1 hik.2 hk.symm
  have := card_le_card hsub2
  rw [card_sdiff_of_subset hD, Nat.card_Icc, hDcard] at this
  omega

end SP
end ShiftedOOF
