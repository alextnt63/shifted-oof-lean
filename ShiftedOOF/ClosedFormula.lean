import ShiftedOOF.Pfaffian

set_option linter.style.header false

/-!
# §6. A closed formula for the number of terms

Lemma 13 (only the first row is flagged), Theorem 14 (flagged one-row `Q`-functions),
Corollaries 15–17.
-/

namespace ShiftedOOF

open Finset

/-- `Q_k(1^F) = [t^k] ((1+t)/(1-t))^F = ∑_{d ≥ 1} 2^d C(F,d) C(k-1,d-1)`, `Q_0 = 1`,
  `Q_k = 0` for `k < 0`. -/
def QF (F : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0 else if k = 0 then 1 else
    ∑ d ∈ Icc 1 k.toNat, 2 ^ d * (F.choose d : ℤ) * ((k.toNat - 1).choose (d - 1) : ℤ)

/-- `cd` order implies order of absolute values. -/
theorem absv_le_of_cd_le {n ℓ : ℕ} {μ : Fin ℓ → ℕ} (T : Filling n ℓ μ) (u v : Cell ℓ μ)
    (h : T.cd u ≤ T.cd v) : T.absv u ≤ T.absv v := by
  unfold Filling.cd at h
  have : 1 ≤ T.absv u := by simp [Filling.absv]
  cases hp : T.pr u <;> cases hq : T.pr v <;> simp only [code, hp, hq] at h <;> simp at h <;> omega

theorem SP.part_lt (la : SP) {i j : ℕ} (hij : i < j) (hj : j < la.len) : la.part j < la.part i := by
  have h := SP.getElem_lt (la := la) hij hj
  simp only [SP.part, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by unfold SP.len at hj; omega),
    List.getElem?_eq_getElem (by unfold SP.len at hj; omega)]
  simpa using h

/-- `c < λ_r` iff `r ≤ f_c` (1-based `r`). -/
theorem lt_part_iff_le_f (la : SP) (c r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ la.len) :
    c < la.part (r - 1) ↔ r ≤ la.f c := by
  constructor
  · intro h
    have : range r ⊆ (range la.len).filter fun k => c < la.part k := by
      intro k hk
      simp only [mem_range] at hk
      simp only [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge k (r - 1) with hk' | hk'
      · exact lt_trans h (la.part_lt hk' (by omega))
      · have : k = r - 1 := by omega
        rw [this]; exact h
    have := card_le_card this
    simpa [SP.f] using this
  · intro h
    by_contra hn
    push Not at hn
    have : (range la.len).filter (fun k => c < la.part k) ⊆ range (r - 1) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk
      simp only [mem_range]
      by_contra hk'
      push Not at hk'
      rcases Nat.lt_or_ge (r - 1) k with hlt | hge
      · have := la.part_lt hlt hk.1; omega
      · have : k = r - 1 := by omega
        rw [this] at hk; omega
    have := card_le_card this
    simp at this
    unfold SP.f at h
    omega

theorem SP.f_anti (la : SP) {c c' : ℕ} (h : c ≤ c') : la.f c' ≤ la.f c := by
  apply card_le_card
  intro k
  simp only [mem_filter, mem_range]
  intro hk; exact ⟨hk.1, by omega⟩

/-- In a strict list, `l_i + (i - k) ≤ l_k` for `k ≤ i`. -/
theorem strict_gap (l : List ℕ) (hl : l.Pairwise (· > ·)) {k i : ℕ} (hki : k ≤ i)
    (hi : i < l.length) : l.getD i 0 + (i - k) ≤ l.getD k 0 := by
  induction i with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ i ih =>
    rcases Nat.lt_or_ge k (i + 1) with hk | hk
    · have h1 := ih (by omega) (by omega)
      have h2 := List.pairwise_iff_getElem.mp hl i (i + 1) (by omega) hi (by omega)
      have e1 : l.getD i 0 = l[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]
      have e2 : l.getD (i + 1) 0 = l[i + 1] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [e1] at h1
      rw [e2]
      omega
    · have : k = i + 1 := by omega
      subst this; simp

theorem getD_eq_get' (l : List ℕ) (k : ℕ) (h : k < l.length) : l.getD k 0 = l.get ⟨k, h⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Going up a column, `|T|` weakly decreases: from `(i, t)` to `(a, b)` with `a ≤ i`, `a+b = i+t`. -/
theorem col_up {n : ℕ} (l : List ℕ) (hl : l.Pairwise (· > ·))
    (T : Filling n l.length (fun i => l.get i)) (hT : IsMSTP T)
    (i t : ℕ) (hi : i < l.length) (ht : t < l.get ⟨i, hi⟩) :
    ∀ d a b (ha : a < l.length) (hb : b < l.get ⟨a, ha⟩), a + d = i → a + b = i + t →
      T.absv ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ≤ T.absv ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := by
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
    have ha1 : a + 1 < l.length := by omega
    have hgap := strict_gap l hl (k := a + 1) (i := i) (by omega) hi
    rw [getD_eq_get' l i hi, getD_eq_get' l (a + 1) ha1] at hgap
    have hb1 : b - 1 < l.get ⟨a + 1, ha1⟩ := by omega
    have hc := hT.col_mono ⟨a, ha⟩ ⟨a + 1, ha1⟩ b (b - 1) hb hb1 rfl (by simp; omega)
    have h3 := absv_le_of_cd_le T _ _ hc
    have h4 := ih (a + 1) (b - 1) ha1 hb1 (by omega) (by omega)
    exact le_trans h3 h4

/-- On `SOOT`, the flag holds at every cell (via `flag_remark`). -/
theorem soot_all_cells (la : SP) (l : List ℕ)
    (T : Filling la.len l.length (fun i => l.get i)) (hT : T ∈ SP.SOOTL la l) :
    ∀ u, content u < la.toStrictPart.lam (T.r u) := by
  classical
  simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and] at hT
  obtain ⟨hT', h⟩ := hT
  intro u
  obtain ⟨i, ⟨t, ht⟩⟩ := u
  have hall := flag_remark la.toStrictPart (rowOf T hT' i) (fun t' ht' hp => by
    rw [rowOf_primed T hT' i t' ht'] at hp
    rw [gval_rowOf la.toStrictPart T hT' i t' ht']
    exact h _ hp) t ht
  rw [gval_rowOf la.toStrictPart T hT' i t ht] at hall
  simp only [content]
  omega

/-- The flag at a cell in terms of `f_c`. -/
theorem flag_iff (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (T : Filling la.len ℓ μf) (u : Cell ℓ μf) :
    content u < la.toStrictPart.lam (T.r u) ↔ la.len + 1 - la.f (content u) ≤ T.absv u := by
  have hv := (T u).1.isLt
  have := lt_part_iff_le_f la (content u) (la.len - (T u).1.val) (by omega) (by omega)
  simp only [SP.toStrictPart, Filling.r, Filling.absv]
  rw [this]
  omega

/-- **Lemma 13 (lem:firstrow).** Only the first row is flagged (`μ` strict). -/
theorem lem_firstrow (la : SP) (l : List ℕ) (hl : 0 < l.length) (hstrict : l.Pairwise (· > ·))
    (T : Filling la.len l.length (fun i => l.get i)) :
    T ∈ SP.SOOTL la l ↔
      T ∈ SP.MSTPL la.len l ∧
        ∀ (j : ℕ) (hj : j < l.get ⟨0, hl⟩),
          la.len + 1 - la.f j ≤ T.absv ⟨⟨0, hl⟩, ⟨j, hj⟩⟩ := by
  classical
  constructor
  · intro hT
    refine ⟨Finset.mem_of_mem_filter _ hT, fun j hj => ?_⟩
    exact (flag_iff la T ⟨⟨0, hl⟩, ⟨j, hj⟩⟩).mp (soot_all_cells la l T hT _)
  · rintro ⟨hM, hrow⟩
    have hM' : IsMSTP T := by simpa [SP.MSTPL, MSTP] using hM
    simp only [SP.SOOTL, SOOT, mem_filter]
    refine ⟨hM, fun u _ => ?_⟩
    obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := u
    have hgap := strict_gap l hstrict (k := 0) (i := i) (by omega) hi
    rw [getD_eq_get' l i hi, getD_eq_get' l 0 hl] at hgap
    have hj : i + t < l.get ⟨0, hl⟩ := by
      have : t < l.get ⟨i, hi⟩ := ht
      omega
    have h1 := hrow (i + t) hj
    have h2 := col_up l hstrict T hM' i t hi ht i 0 (i + t) hl hj (by omega) (by omega)
    have h3 := SP.f_anti la (show t ≤ i + t by omega)
    have h4 : la.len + 1 - la.f (content (⟨⟨i, hi⟩, ⟨t, ht⟩⟩ : Cell l.length (fun i => l.get i))) ≤
        T.absv ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := by
      simp only [content]; omega
    have := (flag_iff la T _).mpr h4
    simp only [content] at this ⊢
    omega

/-- The arithmetic identity behind Prop. (tworow):
  `∑_{y<n} ((n - max(y,q)) + (n - max(y+1,q))) = 2q(n-q) + (n-q)²`. -/
theorem tworow_sum (n q : ℕ) (hq : q ≤ n) :
    ∑ y ∈ range n, ((n - max y q) + (n - max (y + 1) q)) = 2 * q * (n - q) + (n - q) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = q + d := ⟨n - q, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ y ∈ range q, ((q + d - max y q) + (q + d - max (y + 1) q)) = q * (2 * d) := by
    rw [Finset.sum_congr rfl (g := fun _ => 2 * d)]
    · simp
    · intro y hy; simp at hy; omega
  have h2 : ∀ d', d' ≤ d → ∑ y ∈ range d', ((q + d - max (q + y) q) + (q + d - max (q + y + 1) q)) =
      d' * (2 * d) - d' ^ 2 := by
    intro d' hd'
    induction d' with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have : max (q + k) q = q + k := by omega
      have : max (q + k + 1) q = q + k + 1 := by omega
      simp only [*]
      have hk : k * (2 * d) ≥ k ^ 2 := by nlinarith
      zify [hk, show (k + 1) * (2 * d) ≥ (k + 1) ^ 2 by nlinarith,
        show q + d ≥ q + k by omega, show q + d ≥ q + k + 1 by omega]
      ring
  rw [h1, h2 d le_rfl]
  have : d * (2 * d) ≥ d ^ 2 := by nlinarith
  rw [show q + d - q = d by omega]
  zify [this]
  ring


/-! ## Proposition 12 (prop:tworow): `R_1 = f_0 = ℓ(λ)`, `R_2 = f_1 (2 f_0 - f_1)` -/

theorem SP.f_zero (la : SP) : la.f 0 = la.len := by
  unfold SP.f
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro k hk
  simp only [mem_range] at hk
  have := la.toStrictPart.pos (k + 1) (by omega) (by omega)
  simpa [SP.toStrictPart] using this

theorem SP.f_le (la : SP) (c : ℕ) : la.f c ≤ la.len := by
  unfold SP.f; exact (card_filter_le _ _).trans (by simp)

theorem card_fin_ge (n m : ℕ) : (univ.filter fun k : Fin n => m ≤ k.val).card = n - m := by
  have : (univ.filter fun k : Fin n => m ≤ k.val).map Fin.valEmbedding = Ico m n := by
    ext x; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map, this, Nat.card_Ico]

/-- One-row fillings of `[1]` and `[2]`. -/
def mk1 {n : ℕ} (k : Fin n) : Filling n [1].length (fun i => [1].get i) := fun _ => (k, false)
def mk2 {n : ℕ} (y : Fin n) (v : Fin n × Bool) : Filling n [2].length (fun i => [2].get i) :=
  fun u => if u.2.val = 0 then (y, false) else v

theorem fin1_eq (i : Fin [1].length) : i = ⟨0, by simp⟩ := Fin.ext (by show i.val = 0; have : i.val < 1 := i.isLt; omega)
theorem fin2r_eq (i : Fin [2].length) : i = ⟨0, by simp⟩ := Fin.ext (by show i.val = 0; have : i.val < 1 := i.isLt; omega)

theorem mk1_mstp {n : ℕ} (k : Fin n) : IsMSTP (mk1 k) := by
  refine ⟨fun i t h => ?_, fun i i' t t' _ _ h1 _ => ?_, fun i t t' ht ht' _ _ _ => ?_,
    fun i i' t t' _ _ h1 _ _ _ => ?_, fun i h => rfl⟩
  · have := fin1_eq i; subst this; simp at h
  · have := fin1_eq i; have := fin1_eq i'; subst_vars; simp at h1
  · have := fin1_eq i; subst this; simp at ht'; omega
  · have := fin1_eq i; have := fin1_eq i'; subst_vars; simp at h1

theorem soot1_eq (la : SP) :
    SP.SOOTL la [1] = univ.image (mk1 (n := la.len)) := by
  classical
  ext T
  rw [lem_firstrow la [1] (by simp) (by decide) T]
  simp only [mem_image, mem_univ, true_and, SP.MSTPL, MSTP, mem_filter]
  constructor
  · rintro ⟨hT, -⟩
    refine ⟨(T ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩).1, ?_⟩
    funext u
    obtain ⟨i, t⟩ := u
    have hi := fin1_eq i; subst hi
    have ht : t = ⟨0, by simp⟩ := Fin.ext (by show t.val = 0; have : t.val < 1 := t.isLt; omega)
    subst ht
    have hd := hT.diag ⟨0, by simp⟩ (by simp)
    simp only [mk1]
    ext
    · rfl
    · simpa [Filling.pr] using hd.symm
  · rintro ⟨k, rfl⟩
    refine ⟨mk1_mstp k, fun j hj => ?_⟩
    have : j = 0 := by simp at hj; omega
    subst this
    simp [mk1, Filling.absv, SP.f_zero]

theorem prop_tworow_R1 (la : SP) : (SP.SOOTL la [1]).card = la.len := by
  rw [soot1_eq, card_image_of_injective _ (fun a b h => by
    have := congrFun h ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    simpa [mk1] using this), card_univ, Fintype.card_fin]


theorem mk2_mstp {n : ℕ} (y : Fin n) (v : Fin n × Bool)
    (hc : code (y.val + 1) false ≤ code (v.1.val + 1) v.2) : IsMSTP (mk2 y v) := by
  refine ⟨fun i t h => ?_, fun i i' t t' _ _ h1 _ => ?_, fun i t t' ht ht' htt' hp _ => ?_,
    fun i i' t t' _ _ h1 _ _ _ => ?_, fun i h => ?_⟩
  · have := fin2r_eq i; subst this
    have : t = 0 := by simp at h; omega
    subst this
    simpa [mk2, Filling.cd, Filling.absv, Filling.pr] using hc
  · have := fin2r_eq i; have := fin2r_eq i'; subst_vars; simp at h1
  · have := fin2r_eq i; subst this
    have : t = 0 := by simp at ht'; omega
    subst this
    simp [mk2, Filling.pr] at hp
  · have := fin2r_eq i; have := fin2r_eq i'; subst_vars; simp at h1
  · simp [mk2, Filling.pr]

/-- The admissible pairs `(T(1,1), T(1,2))` for `μ = (2)`. -/
def pairs2 (la : SP) : Finset (Fin la.len × (Fin la.len × Bool)) :=
  univ.filter fun p => code (p.1.val + 1) false ≤ code (p.2.1.val + 1) p.2.2 ∧
    la.len + 1 - la.f 1 ≤ p.2.1.val + 1

theorem soot2_eq (la : SP) :
    SP.SOOTL la [2] = (pairs2 la).image (fun p => mk2 p.1 p.2) := by
  classical
  ext T
  rw [lem_firstrow la [2] (by simp) (by decide) T]
  simp only [mem_image, SP.MSTPL, MSTP, mem_filter, mem_univ, true_and, pairs2]
  have c0 : (0 : ℕ) < [2].get ⟨0, by simp⟩ := by simp
  have c1 : (1 : ℕ) < [2].get ⟨0, by simp⟩ := by simp
  constructor
  · rintro ⟨hT, hrow⟩
    refine ⟨((T ⟨⟨0, by simp⟩, ⟨0, c0⟩⟩).1, T ⟨⟨0, by simp⟩, ⟨1, c1⟩⟩), ⟨?_, ?_⟩, ?_⟩
    · have h := hT.row_mono ⟨0, by simp⟩ 0 c1
      have hd := hT.diag ⟨0, by simp⟩ c0
      simp only [Filling.cd, Filling.absv, Filling.pr] at h hd
      convert h using 2
      exact hd.symm
    · simpa [Filling.absv] using hrow 1 c1
    · funext u
      obtain ⟨i, t⟩ := u
      have hi := fin2r_eq i; subst hi
      have ht : t.val = 0 ∨ t.val = 1 := by have : t.val < 2 := t.isLt; omega
      rcases ht with ht | ht
      · have : t = ⟨0, c0⟩ := Fin.ext ht
        subst this
        have hd := hT.diag ⟨0, by simp⟩ c0
        simp only [mk2]
        ext
        · rfl
        · simpa [Filling.pr] using hd.symm
      · have : t = ⟨1, c1⟩ := Fin.ext ht
        subst this
        simp [mk2]
  · rintro ⟨⟨y, v⟩, ⟨hc, hf⟩, rfl⟩
    refine ⟨mk2_mstp y v hc, fun j hj => ?_⟩
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · simp [mk2, Filling.absv, SP.f_zero]
    · simpa [mk2, Filling.absv] using hf

theorem mk2_inj {n : ℕ} : Function.Injective (fun p : Fin n × (Fin n × Bool) => mk2 p.1 p.2) := by
  rintro ⟨y, v⟩ ⟨y', v'⟩ h
  have h0 := congrFun h ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have h1 := congrFun h ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  simp [mk2] at h0 h1
  simp [h0, h1]

theorem fiber_card (la : SP) (y : Fin la.len) :
    (univ.filter fun v : Fin la.len × Bool => code (y.val + 1) false ≤ code (v.1.val + 1) v.2 ∧
        la.len + 1 - la.f 1 ≤ v.1.val + 1).card =
      (la.len - max y.val (la.len - la.f 1)) + (la.len - max (y.val + 1) (la.len - la.f 1)) := by
  classical
  have hf := SP.f_le la 1
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib, ← card_filter, ← card_filter]
  rw [add_comm]
  congr 1
  · rw [← card_fin_ge la.len (max y.val (la.len - la.f 1))]
    congr 1; ext k; simp only [mem_filter, mem_univ, true_and, code]; simp; omega
  · rw [← card_fin_ge la.len (max (y.val + 1) (la.len - la.f 1))]
    congr 1; ext k; simp only [mem_filter, mem_univ, true_and, code]; simp; omega

theorem prop_tworow (la : SP) :
    SP.R la 1 = la.f 0 ∧ la.f 0 = la.len ∧ SP.R la 2 = la.f 1 * (2 * la.f 0 - la.f 1) := by
  classical
  refine ⟨?_, SP.f_zero la, ?_⟩
  · simp only [SP.R, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    rw [prop_tworow_R1, SP.f_zero]
  · simp only [SP.R, if_neg (show (2 : ℕ) ≠ 0 by omega)]
    rw [soot2_eq, card_image_of_injective _ mk2_inj, SP.f_zero]
    have hP : (pairs2 la).card = ∑ y : Fin la.len,
        ((la.len - max y.val (la.len - la.f 1)) + (la.len - max (y.val + 1) (la.len - la.f 1))) := by
      unfold pairs2
      rw [card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      rw [← fiber_card la y, card_filter]
    rw [hP, Fin.sum_univ_eq_sum_range (fun y =>
      (la.len - max y (la.len - la.f 1)) + (la.len - max (y + 1) (la.len - la.f 1))),
      tworow_sum la.len _ (by omega)]
    have hf := SP.f_le la 1
    rw [show la.len - (la.len - la.f 1) = la.f 1 by omega]
    have h2 : 2 * la.len ≥ la.f 1 := by omega
    zify [h2, hf]
    ring

open Classical in
/-- `W(F_1, …, F_a)`: weakly decreasing `u_1 ≥ ⋯ ≥ u_a ≥ 1` with `u_t ≤ F_t`, each weighted by
  `2^{#distinct values}`. Values are bounded by `∑ F`, which is `≥` every `F_t`. -/
noncomputable def Wflag (a : ℕ) (F : Fin a → ℕ) : ℕ :=
  ∑ u ∈ (univ : Finset (Fin a → Fin (∑ t, F t + 1))).filter
      (fun u => Antitone u ∧ ∀ t, 1 ≤ (u t).val ∧ (u t).val ≤ F t),
    2 ^ (univ.image u).card


/-! ## Proof of Theorem 14 and Corollary 15

`Gw B F n c` is the weighted count of flagged sequences with all values `≥ c`. Peeling off the
smallest value gives `(1 - X) g_c = (1 + X) g_{c+1}` for its generating series, and the same for
the one-row `Q`-functions. Since `(1+X)/(1-X)` times its value at `-X` is `1`, this yields the
recursion `∑_k (-1)^k Q_k(F_a) W(F_1..F_{a-k}) = 0`, and Cramer's rule turns it into the
determinant. -/

namespace OneRow

open PowerSeries

open Classical in
/-- Weighted count of weakly decreasing `u : Fin n → Fin B` with `c ≤ u t ≤ F t`. -/
noncomputable def Gw (B : ℕ) (F : ℕ → ℕ) (n c : ℕ) : ℤ :=
  ∑ u ∈ (univ : Finset (Fin n → Fin B)).filter
      (fun u => Antitone u ∧ ∀ t : Fin n, c ≤ (u t).val ∧ (u t).val ≤ F t),
    (2 : ℤ) ^ (univ.image u).card

theorem Gw_zero (B : ℕ) (F : ℕ → ℕ) (c : ℕ) : Gw B F 0 c = 1 := by
  classical
  unfold Gw
  rw [Finset.sum_eq_single (fun t => t.elim0)]
  · simp
  · intro u _ hu; exact absurd (Subsingleton.elim u _) hu
  · intro h; exfalso; apply h
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun i => i.elim0, fun t => t.elim0⟩

theorem Gw_empty (B : ℕ) (F : ℕ → ℕ) (n c : ℕ) (h : F n < c) : Gw B F (n + 1) c = 0 := by
  classical
  unfold Gw
  apply Finset.sum_eq_zero
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu
  have := hu.2 (Fin.last n)
  simp at this
  omega

theorem Gw_congr (B : ℕ) (F F' : ℕ → ℕ) (n c : ℕ) (h : ∀ t < n, F t = F' t) :
    Gw B F n c = Gw B F' n c := by
  classical
  unfold Gw
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro u _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun t => by rw [← h t t.isLt]; exact h2 t⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun t => by rw [h t t.isLt]; exact h2 t⟩


theorem image_snoc {B n : ℕ} (u : Fin n → Fin B) (x : Fin B) :
    (univ.image (Fin.snoc (α := fun _ => Fin B) u x)) = insert x (univ.image u) := by
  classical
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert]
  rw [Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

theorem antitone_snoc {B n : ℕ} (u : Fin n → Fin B) (x : Fin B) (hu : Antitone u)
    (hx : ∀ t, x ≤ u t) : Antitone (Fin.snoc (α := fun _ => Fin B) u x) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact le_refl _
    | cast i => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hx i
  | cast j =>
    induction i using Fin.lastCases with
    | last =>
      exfalso
      have := Fin.castSucc_lt_last j
      exact absurd hij (not_le.mpr this)
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact hu (Fin.castSucc_le_castSucc_iff.mp hij)

theorem Gw_succ (B : ℕ) (F : ℕ → ℕ) (n c : ℕ) (hB : F n < B) :
    Gw B F (n + 1) c = Gw B F (n + 1) (c + 1) +
      if c ≤ F n then Gw B F n c + Gw B F n (c + 1) else 0 := by
  classical
  unfold Gw
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun u : Fin (n + 1) → Fin B => (u (Fin.last n)).val = c), add_comm]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne⟩
      refine ⟨ha, fun t => ⟨?_, (hb t).2⟩⟩
      have h1 : (u (Fin.last n)).val ≤ (u t).val := ha (Fin.le_last t)
      have h2 := (hb (Fin.last n)).1
      omega
    · rintro ⟨ha, hb⟩
      refine ⟨⟨ha, fun t => ⟨by have := (hb t).1; omega, (hb t).2⟩⟩, ?_⟩
      have := (hb (Fin.last n)).1; omega
  · split_ifs with hc
    · have hcB : c < B := by omega
      rw [Finset.filter_filter]
      rw [Finset.sum_nbij' (fun u => Fin.init u) (fun u' => Fin.snoc (α := fun _ => Fin B) u' ⟨c, hcB⟩)
        (t := (univ : Finset (Fin n → Fin B)).filter
          (fun u => Antitone u ∧ ∀ t : Fin n, c ≤ (u t).val ∧ (u t).val ≤ F t))
        (g := fun u' => (2 : ℤ) ^ (univ.image (Fin.snoc (α := fun _ => Fin B) u' ⟨c, hcB⟩)).card)]
      · simp only [image_snoc]
        rw [← Finset.sum_filter_add_sum_filter_not _
          (fun u : Fin n → Fin B => (⟨c, hcB⟩ : Fin B) ∈ univ.image u)]
        have e1 : ∀ u ∈ ((univ : Finset (Fin n → Fin B)).filter
            (fun u => Antitone u ∧ ∀ t : Fin n, c ≤ (u t).val ∧ (u t).val ≤ F t)).filter
            (fun u : Fin n → Fin B => (⟨c, hcB⟩ : Fin B) ∈ univ.image u),
            (2 : ℤ) ^ (insert (⟨c, hcB⟩ : Fin B) (univ.image u)).card = 2 ^ (univ.image u).card := by
          intro u hu
          rw [Finset.card_insert_of_mem (Finset.mem_filter.mp hu).2]
        have e2 : ∀ u ∈ ((univ : Finset (Fin n → Fin B)).filter
            (fun u => Antitone u ∧ ∀ t : Fin n, c ≤ (u t).val ∧ (u t).val ≤ F t)).filter
            (fun u : Fin n → Fin B => ¬ (⟨c, hcB⟩ : Fin B) ∈ univ.image u),
            (2 : ℤ) ^ (insert (⟨c, hcB⟩ : Fin B) (univ.image u)).card =
              2 ^ (univ.image u).card + 2 ^ (univ.image u).card := by
          intro u hu
          rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hu).2]
          ring
        rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib]
        have e3 : ((univ : Finset (Fin n → Fin B)).filter
            (fun u => Antitone u ∧ ∀ t : Fin n, c ≤ (u t).val ∧ (u t).val ≤ F t)).filter
            (fun u : Fin n → Fin B => ¬ (⟨c, hcB⟩ : Fin B) ∈ univ.image u) =
            (univ : Finset (Fin n → Fin B)).filter
            (fun u => Antitone u ∧ ∀ t : Fin n, c + 1 ≤ (u t).val ∧ (u t).val ≤ F t) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_image, not_exists]
          constructor
          · rintro ⟨⟨ha, hb⟩, hne⟩
            refine ⟨ha, fun t => ⟨?_, (hb t).2⟩⟩
            have h1 := (hb t).1
            have h2 := hne t
            have : (u t).val ≠ c := fun h => h2 (Fin.ext h)
            omega
          · rintro ⟨ha, hb⟩
            refine ⟨⟨ha, fun t => ⟨by have := (hb t).1; omega, (hb t).2⟩⟩, fun t h => ?_⟩
            have := (hb t).1
            rw [h] at this
            simp at this
        rw [← add_assoc, Finset.sum_filter_add_sum_filter_not, e3]
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        obtain ⟨⟨ha, hb⟩, hl⟩ := hu
        refine ⟨fun i j hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij), fun t => ?_⟩
        have := hb (Fin.castSucc t)
        simpa [Fin.init] using this
      · intro u' hu'
        simp only [mem_filter, mem_univ, true_and] at hu' ⊢
        obtain ⟨ha, hb⟩ := hu'
        refine ⟨⟨antitone_snoc u' _ ha (fun t => by
          show c ≤ (u' t).val; exact (hb t).1), fun t => ?_⟩, by simp⟩
        induction t using Fin.lastCases with
        | last => simp; omega
        | cast t => simpa using hb t
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        have : (⟨c, hcB⟩ : Fin B) = u (Fin.last n) := Fin.ext hu.2.symm
        rw [this]
        exact Fin.snoc_init_self u
      · intro u' _
        exact Fin.init_snoc _ _
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        have : (⟨c, hcB⟩ : Fin B) = u (Fin.last n) := Fin.ext hu.2.symm
        rw [this, Fin.snoc_init_self u]
    · apply Finset.sum_eq_zero
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      have := (hu.1.2 (Fin.last n)).2
      simp only [Fin.val_last] at this
      omega

/-! ### Generating functions -/

/-- `∑_n G(n, c) X^n`. -/
noncomputable def gs (B : ℕ) (F : ℕ → ℕ) (c : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => Gw B F n c

theorem gs_rec (B : ℕ) (F : ℕ → ℕ) (c : ℕ) (hB : ∀ t, F t < B) (hc : ∀ t, c ≤ F t) :
    (1 - X) * gs B F c = (1 + X) * gs B F (c + 1) := by
  ext n
  rcases n with _ | n
  · simp [gs, Gw_zero, sub_mul, add_mul]
  · have := Gw_succ B F n c (hB n)
    rw [if_pos (hc n)] at this
    simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_succ_X_mul, gs, coeff_mk]
    linarith

theorem one_sub_X_ne : (1 - X : PowerSeries ℤ) ≠ 0 := by
  intro h; have := congrArg (coeff 0) h; simp at this

theorem one_add_X_ne : (1 + X : PowerSeries ℤ) ≠ 0 := by
  intro h; have := congrArg (coeff 0) h; simp at this

theorem rescale_one_sub_X : rescale (-1 : ℤ) (1 - X) = 1 + X := by
  ext n
  rw [coeff_rescale]
  rcases n with _ | _ | n <;> simp [coeff_X, coeff_one]

theorem rescale_one_add_X : rescale (-1 : ℤ) (1 + X) = 1 - X := by
  ext n
  rw [coeff_rescale]
  rcases n with _ | _ | n <;> simp [coeff_X, coeff_one]

/-! ### The one-row `Q`-functions -/

/-- Coefficients of `(X/(1-X))^d`. -/
def Yc (d k : ℕ) : ℤ :=
  if d = 0 then (if k = 0 then 1 else 0) else if k = 0 then 0 else ((k - 1).choose (d - 1) : ℤ)

noncomputable def Ys (d : ℕ) : PowerSeries ℤ := PowerSeries.mk (Yc d)

theorem Ys_zero : Ys 0 = 1 := by
  ext k; simp [Ys, Yc, coeff_one]

theorem Ys_succ (d : ℕ) : (1 - X) * Ys (d + 1) = X * Ys d := by
  ext n
  rcases n with _ | n
  · simp [Ys, Yc]
  · simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, Ys, coeff_mk, Yc]
    rcases n with _ | n
    · rcases d with _ | d <;> simp
    · rcases d with _ | d
      · simp
      · simp [Nat.choose_succ_succ]

def Acoef (g d : ℕ) : ℤ := (g.choose d : ℤ) * 2 ^ d

noncomputable def QsSum (g : ℕ) : PowerSeries ℤ := ∑ d ∈ range (g + 1), Acoef g d • Ys d

theorem QsSum_zero : QsSum 0 = 1 := by
  simp [QsSum, Acoef, Ys_zero]

theorem QsSum_rec (g : ℕ) : (1 - X) * QsSum (g + 1) = (1 + X) * QsSum g := by
  have h1 : QsSum (g + 1) = ∑ d ∈ range (g + 1),
      ((2 * Acoef g d) • Ys (d + 1) + Acoef g (d + 1) • Ys (d + 1)) + Ys 0 := by
    unfold QsSum
    rw [sum_range_succ']
    congr 1
    · apply sum_congr rfl
      intro d _
      rw [← add_smul]
      congr 1
      unfold Acoef
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    · simp [Acoef]
  have h2 : (1 - X) * QsSum g =
      ∑ d ∈ range (g + 1), Acoef g (d + 1) • (X * Ys d) + (1 - X) * Ys 0 := by
    unfold QsSum
    rw [sum_range_succ' _ g, sum_range_succ (fun d => Acoef g (d + 1) • (X * Ys d))]
    rw [show Acoef g (g + 1) = 0 by simp [Acoef, Nat.choose_succ_self]]
    simp only [mul_add, mul_sum, mul_smul_comm, Ys_succ, zero_smul, add_zero]
    simp [Acoef]
  have h3 : X * QsSum g = ∑ d ∈ range (g + 1), Acoef g d • (X * Ys d) := by
    unfold QsSum; rw [mul_sum]; simp only [mul_smul_comm]
  rw [h1, mul_add, mul_sum]
  simp only [mul_add, mul_smul_comm, Ys_succ]
  rw [sum_add_distrib]
  have h4 : ∑ d ∈ range (g + 1), (2 * Acoef g d) • (X * Ys d) = 2 * (X * QsSum g) := by
    rw [h3, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_smul_comm, mul_smul]
    simp [two_smul, two_mul]
  rw [h4, add_assoc, ← h2]
  ring

theorem sum_Icc_one (f : ℕ → ℤ) (m : ℕ) : ∑ d ∈ Icc 1 m, f d = ∑ d ∈ range m, f (d + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem QF_nat (g k : ℕ) : QF g k = ∑ d ∈ range (g + 1), Acoef g d * Yc d k := by
  rcases k with _ | k
  · simp only [QF, Nat.cast_zero, lt_self_iff_false, if_false, if_true]
    rw [sum_eq_single 0]
    · simp [Acoef, Yc]
    · intro d _ hd; simp [Yc, hd]
    · simp
  · have h0 : ¬ ((k + 1 : ℕ) : ℤ) < 0 := by omega
    have h1 : ¬ ((k + 1 : ℕ) : ℤ) = 0 := by omega
    simp only [QF, if_neg h0, if_neg h1, Int.toNat_natCast, Nat.add_sub_cancel]
    rw [sum_Icc_one, sum_range_succ' (fun d => Acoef g d * Yc d (k + 1)),
      show Yc 0 (k + 1) = 0 by simp [Yc]]
    simp only [mul_zero, add_zero]
    have hA : ∑ d ∈ range (k + 1), (2 : ℤ) ^ (d + 1) * ((g.choose (d + 1) : ℕ) : ℤ) *
        ((k.choose (d + 1 - 1) : ℕ) : ℤ) = ∑ d ∈ range (g + k + 1),
          (2 : ℤ) ^ (d + 1) * (g.choose (d + 1) : ℤ) * (k.choose d : ℤ) := by
      apply sum_subset (by intro x; simp; omega)
      intro x _ hx
      simp at hx
      simp [Nat.choose_eq_zero_of_lt (show k < x by omega)]
    have hB : ∑ d ∈ range g, Acoef g (d + 1) * Yc (d + 1) (k + 1) = ∑ d ∈ range (g + k + 1),
          (2 : ℤ) ^ (d + 1) * (g.choose (d + 1) : ℤ) * (k.choose d : ℤ) := by
      apply sum_subset_zero_on_sdiff (by intro x; simp; omega)
      · intro x hx
        simp at hx
        simp [Nat.choose_eq_zero_of_lt (show g < x + 1 by omega)]
      · intro x _
        rw [show Yc (x + 1) (k + 1) = (k.choose x : ℤ) by simp [Yc]]
        simp only [Acoef]
        push_cast
        ring
    rw [hA, hB]

theorem QF_coeff (g k : ℕ) : QF g k = coeff k (QsSum g) := by
  rw [QF_nat]
  simp [QsSum, map_sum, Ys, mul_comm]

theorem gs_const_top (B f : ℕ) : gs B (fun _ => f) (f + 1) = 1 := by
  ext k
  rcases k with _ | k
  · simp [gs, Gw_zero]
  · simp only [gs, coeff_mk, coeff_one]
    rw [Gw_empty B _ k (f + 1) (by omega)]
    simp

theorem gs_const (B f : ℕ) (hf : f < B) : ∀ d ≤ f + 1, gs B (fun _ => f) (f + 1 - d) = QsSum d := by
  intro d
  induction d with
  | zero => intro _; simp [gs_const_top, QsSum_zero]
  | succ d ih =>
    intro hd
    have hc1 : f + 1 - d = (f + 1 - (d + 1)) + 1 := by omega
    have e1 := gs_rec B (fun _ => f) (f + 1 - (d + 1)) (fun _ => hf) (fun _ => by omega)
    rw [← hc1, ih (by omega), ← QsSum_rec] at e1
    exact mul_left_cancel₀ one_sub_X_ne e1

/-! ### The recursion `∑_k (-1)^k Q_k(F_a) W(F_1..F_{a-k}) = 0` -/

theorem main_rec (B a f : ℕ) (F : ℕ → ℕ) (ha : 1 ≤ a) (hB : ∀ t, F t < B) (hfB : f < B)
    (hf : ∀ t, f ≤ F t) (hfa : F (a - 1) ≤ f) :
    ∀ d ≤ f + 1, coeff a (rescale (-1 : ℤ) (gs B (fun _ => f) (f + 1 - d)) *
      gs B F (f + 1 - d)) = 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [gs_const_top B f, map_one, one_mul]
    simp only [gs, coeff_mk]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact Gw_empty B F a' (f + 1) (by simp at hfa; omega)
  | succ d ih =>
    intro hd
    rw [← ih (by omega)]
    congr 1
    have hc1 : f + 1 - d = (f + 1 - (d + 1)) + 1 := by omega
    rw [hc1]
    have hcf : f + 1 - (d + 1) ≤ f := by omega
    apply mul_left_cancel₀ (mul_ne_zero one_sub_X_ne one_add_X_ne)
    have e1 := gs_rec B F (f + 1 - (d + 1)) hB (fun t => le_trans hcf (hf t))
    have e2 := gs_rec B (fun _ => f) (f + 1 - (d + 1)) (fun _ => hfB) (fun _ => hcf)
    have e3 := congrArg (rescale (-1 : ℤ)) e2
    rw [map_mul, map_mul, rescale_one_sub_X, rescale_one_add_X] at e3
    calc (1 - X) * (1 + X) * (rescale (-1 : ℤ) (gs B (fun _ => f) (f + 1 - (d + 1))) *
          gs B F (f + 1 - (d + 1)))
        = ((1 + X) * rescale (-1 : ℤ) (gs B (fun _ => f) (f + 1 - (d + 1)))) *
            ((1 - X) * gs B F (f + 1 - (d + 1))) := by ring
      _ = ((1 - X) * rescale (-1 : ℤ) (gs B (fun _ => f) (f + 1 - (d + 1) + 1))) *
            ((1 + X) * gs B F (f + 1 - (d + 1) + 1)) := by rw [e3, e1]
      _ = _ := by ring

theorem neg_one_pow_sub (m k : ℕ) (h : k ≤ m) :
    (-1 : ℤ) ^ (m - k) = (-1) ^ m * (-1) ^ k := by
  have e : (-1 : ℤ) ^ m = (-1) ^ (m - k) * (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [e, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem rec_sum (B m f : ℕ) (F : ℕ → ℕ) (hm : 1 ≤ m) (hB : ∀ t, F t < B) (hfB : f < B)
    (hf : ∀ t, f ≤ F t) (hfa : F (m - 1) ≤ f) :
    ∑ j ∈ range (m + 1), QF f ((m : ℤ) - j) * ((-1) ^ j * Gw B F j 1) = 0 := by
  have h := main_rec B m f F hm hB hfB hf hfa f (by omega)
  have hq := gs_const B f hfB f (by omega)
  rw [show f + 1 - f = 1 by omega] at hq h
  rw [hq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (rescale (-1 : ℤ) (QsSum f)) * coeff j (gs B F 1))] at h
  rw [← sum_range_reflect] at h
  have h2 : ∑ j ∈ range (m + 1), QF f ((m : ℤ) - j) * ((-1) ^ j * Gw B F j 1) =
      (-1) ^ m * ∑ j ∈ range (m + 1), coeff (m + 1 - 1 - j) (rescale (-1 : ℤ) (QsSum f)) *
        coeff (m - (m + 1 - 1 - j)) (gs B F 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [coeff_rescale, ← QF_coeff, show m - (m + 1 - 1 - j) = j by omega,
      show m + 1 - 1 - j = m - j by omega, neg_one_pow_sub m j (by omega)]
    simp only [gs, coeff_mk]
    rw [show ((m - j : ℕ) : ℤ) = (m : ℤ) - j by omega]
    have : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(QF f (↑m - ↑j) * (-1) ^ j * Gw B F j 1)) * this
  rw [h2, h, mul_zero]

/-! ### Assembly: the determinant, via Cramer's rule -/

theorem QF_neg (F : ℕ) (k : ℤ) (h : k < 0) : QF F k = 0 := by simp [QF, h]

theorem QF_zero' (F : ℕ) : QF F 0 = 1 := by simp [QF]

theorem Wflag_eq_Gw (a : ℕ) (F : Fin a → ℕ) :
    (Wflag a F : ℤ) = Gw (∑ t, F t + 1) (fun t => if h : t < a then F ⟨t, h⟩ else 0) a 1 := by
  classical
  unfold Wflag Gw
  push_cast
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro u _
  simp only [Fin.is_lt, dif_pos, Fin.eta]

open Matrix in
theorem thm_onerow_succ (n : ℕ) (F : Fin (n + 1) → ℕ) (hF : Antitone F) :
    (Wflag (n + 1) F : ℤ) = (Matrix.of fun i j : Fin (n + 1) => QF (F i) (1 + i - j)).det := by
  classical
  rw [Wflag_eq_Gw]
  generalize hBdef : ∑ t, F t + 1 = B
  generalize hF'def : (fun t => if h : t < n + 1 then F ⟨t, h⟩ else 0) = F'
  have hF'i : ∀ i : Fin (n + 1), F' i = F i := by
    intro i; rw [← hF'def]; exact dif_pos i.isLt
  have hF'B : ∀ t, F' t < B := by
    intro t; rw [← hF'def, ← hBdef]; simp only; split_ifs with h
    · have := Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (mem_univ ⟨t, h⟩); omega
    · omega
  have hF'anti : ∀ s t, s ≤ t → t < n + 1 → F' t ≤ F' s := by
    intro s t hst ht
    rw [← hF'def]; simp only [dif_pos ht, dif_pos (show s < n + 1 by omega)]
    exact hF (Fin.mk_le_mk.mpr hst)
  -- the recursion for each length `m`
  have hrec : ∀ m, 1 ≤ m → m ≤ n + 1 →
      ∑ j ∈ range (m + 1), QF (F' (m - 1)) ((m : ℤ) - j) * ((-1) ^ j * Gw B F' j 1) = 0 := by
    intro m hm1 hm2
    have h := rec_sum B m (F' (m - 1)) (fun t => F' (min t (m - 1))) hm1
      (fun t => hF'B _) (hF'B _) (fun t => hF'anti _ _ (min_le_right _ _) (by omega))
      (by simp)
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [Gw_congr B F' (fun t => F' (min t (m - 1))) j 1 (fun t ht => by
      rw [min_eq_left (by omega)])]
  set H := Matrix.of fun i j : Fin (n + 1) => QF (F i) (1 + i - j) with hH
  set v : Fin (n + 1) → ℤ := fun j => (-1) ^ (j : ℕ) * Gw B F' j 1 with hv
  have hHv : H *ᵥ v = Pi.single (Fin.last n) ((-1) ^ n * Gw B F' (n + 1) 1) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hH, hv, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => QF (F i) (1 + (i : ℤ) - j) * ((-1) ^ j * Gw B F' j 1))
      (n + 1)]
    rw [← hF'i i]
    by_cases hi : i = Fin.last n
    · subst hi
      rw [Pi.single_eq_same]
      have h := hrec (n + 1) (by omega) le_rfl
      rw [sum_range_succ] at h
      simp only [Fin.val_last, Nat.add_sub_cancel] at h ⊢
      rw [show ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = 0 by ring, QF_zero'] at h
      have e : ∀ j ∈ range (n + 1), QF (F' n) (1 + (n : ℤ) - j) * ((-1) ^ j * Gw B F' j 1) =
          QF (F' n) (((n + 1 : ℕ) : ℤ) - j) * ((-1) ^ j * Gw B F' j 1) := by
        intro j _; congr 2; push_cast; ring
      rw [sum_congr rfl e]
      rw [pow_succ] at h
      linear_combination h
    · rw [Pi.single_eq_of_ne hi]
      have hin : (i : ℕ) < n := by
        have := i.isLt
        have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
        omega
      have h := hrec ((i : ℕ) + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h
      calc ∑ j ∈ range (n + 1), QF (F' i) (1 + (i : ℤ) - j) * ((-1) ^ j * Gw B F' j 1)
          = ∑ j ∈ range ((i : ℕ) + 1 + 1), QF (F' i) (1 + (i : ℤ) - j) * ((-1) ^ j * Gw B F' j 1) := by
            symm
            apply sum_subset (by intro x; simp; omega)
            intro x hx hx'
            simp at hx hx'
            rw [QF_neg _ _ (by omega), zero_mul]
        _ = ∑ j ∈ range ((i : ℕ) + 1 + 1),
            QF (F' i) ((((i : ℕ) + 1 : ℕ) : ℤ) - j) * ((-1) ^ j * Gw B F' j 1) := by
            apply sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
        _ = 0 := h
  have hcr : Matrix.cramer H (H *ᵥ v) = H.det • v := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h0 := congrFun hcr 0
  rw [Matrix.cramer_apply, hHv, Pi.smul_apply, smul_eq_mul] at h0
  have hv0 : v 0 = 1 := by simp [hv, Gw_zero]
  rw [hv0, mul_one] at h0
  rw [← h0, Matrix.det_succ_column_zero, sum_eq_single (Fin.last n)]
  · rw [Matrix.updateCol_self, Pi.single_eq_same, Fin.succAbove_last]
    have hsub : ((H.updateCol 0 (Pi.single (Fin.last n) ((-1) ^ n * Gw B F' (n + 1) 1))).submatrix
        Fin.castSucc Fin.succ).det = 1 := by
      rw [Matrix.det_of_lowerTriangular]
      · apply prod_eq_one
        intro i _
        simp only [Matrix.submatrix_apply]
        rw [Matrix.updateCol_ne (Fin.succ_ne_zero i)]
        simp only [hH, Matrix.of_apply, Fin.coe_castSucc, Fin.val_succ]
        rw [show 1 + ((i : ℕ) : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) = 0 by push_cast; ring, QF_zero']
      · intro i j hij
        simp only [Matrix.submatrix_apply]
        rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
        simp only [hH, Matrix.of_apply, Fin.coe_castSucc, Fin.val_succ]
        have : i < j := hij
        apply QF_neg
        have : (i : ℕ) < j := this
        push_cast; omega
    rw [hsub, Fin.val_last, mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · intro i _ hi
    rw [Matrix.updateCol_self, Pi.single_eq_of_ne hi]; ring
  · simp


/-! ### Corollary 15: one-row tableaux -/

theorem get_single (a : ℕ) (i : Fin [a].length) : [a].get i = a := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, h⟩ => exact absurd h (by simp)

/-- The cell `(1, j+1)` of the one-row shape `(a)`. -/
def rc {a : ℕ} (j : Fin a) : Cell [a].length (fun i => [a].get i) :=
  ⟨⟨0, by simp⟩, ⟨j.val, j.isLt⟩⟩

/-- The column index of a cell of the one-row shape. -/
def cj {a : ℕ} (c : Cell [a].length (fun i => [a].get i)) : Fin a :=
  ⟨c.2.val, by have := c.2.isLt; simp only [get_single] at this; exact this⟩

theorem rc_cj {a : ℕ} (c : Cell [a].length (fun i => [a].get i)) : rc (cj c) = c := by
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := c
  have : i = 0 := by simp at hi; omega
  subst this
  rfl

theorem cj_rc {a : ℕ} (j : Fin a) : cj (rc j) = j := rfl

section RowFacts

variable {n a : ℕ} (T : Filling n [a].length (fun i => [a].get i))

theorem row_step (hT : IsMSTP T) (j : ℕ) (h : j + 1 < a) :
    code ((T (rc ⟨j, by omega⟩)).1.val + 1) (T (rc ⟨j, by omega⟩)).2 ≤
      code ((T (rc ⟨j + 1, h⟩)).1.val + 1) (T (rc ⟨j + 1, h⟩)).2 :=
  hT.row_mono ⟨0, by simp⟩ j h

theorem row_k_mono (hT : IsMSTP T) : ∀ d (i j : ℕ) (hj : j < a) (_ : i + d = j),
    (T (rc ⟨i, by omega⟩)).1.val ≤ (T (rc ⟨j, hj⟩)).1.val := by
  intro d
  induction d with
  | zero => intro i j hj h; subst h; exact le_rfl
  | succ d ih =>
    intro i j hj h
    have h1 := ih i (i + d) (by omega) rfl
    have h2 := row_step T hT (i + d) (by omega)
    have h3 : (T (rc ⟨i + d, by omega⟩)).1.val ≤ (T (rc ⟨i + d + 1, by omega⟩)).1.val := by
      have := absv_le_of_cd_le T (rc ⟨i + d, by omega⟩) (rc ⟨i + d + 1, by omega⟩) h2
      simpa [Filling.absv] using this
    have e : j = i + d + 1 := by omega
    subst e
    omega

theorem row_k_le (hT : IsMSTP T) {i j : Fin a} (h : i ≤ j) : (T (rc i)).1.val ≤ (T (rc j)).1.val :=
  row_k_mono T hT (j.val - i.val) i j j.isLt (by have : i.val ≤ j.val := h; omega)

theorem primed_first (hT : IsMSTP T) (j : Fin a) (hp : (T (rc j)).2 = true) :
    ∀ i < j, (T (rc i)).1.val < (T (rc j)).1.val := by
  intro i hij
  have hj0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
  have hja := j.isLt
  obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by omega⟩
  have hmj : (T (rc ⟨m, by omega⟩)).1.val < (T (rc j)).1.val := by
    have hle := row_k_le T hT (i := ⟨m, by omega⟩) (j := j) (by show m ≤ j.val; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hs := row_step T hT m (by omega)
      have ej : (⟨m + 1, by omega⟩ : Fin a) = j := Fin.ext hm.symm
      rw [ej, hp] at hs
      rw [heq] at hs
      cases hq : (T (rc ⟨m, by omega⟩)).2
      · rw [hq] at hs; simp [code] at hs; omega
      · have e2 : (T ⟨⟨0, by simp⟩, ⟨m + 1, by simp only [get_single]; omega⟩⟩) = T (rc j) :=
          congrArg T (congrArg rc ej)
        have := hT.primed_row ⟨0, by simp⟩ m (m + 1) (by show m < a; omega) (by show m + 1 < a; omega)
          (by omega) hq (by simp only [Filling.pr]; rw [e2]; exact hp)
        apply this
        simp only [Filling.absv]
        rw [e2, ← heq]; rfl
  have := row_k_le T hT (i := i) (j := ⟨m, by omega⟩) (by show i.val ≤ m; have : i.val < j.val := hij; omega)
  omega

end RowFacts

theorem code_mono (x y : ℕ) (p q : Bool) (h : x < y ∨ (x = y ∧ q = false)) :
    code (x + 1) p ≤ code (y + 1) q := by
  rcases h with h | ⟨rfl, rfl⟩
  · cases p <;> cases q <;> simp [code] <;> omega
  · cases p <;> simp [code] <;> omega

/-- The flagged sequences in `Wflag`. -/
noncomputable def Uset (a : ℕ) (F : Fin a → ℕ) : Finset (Fin a → Fin (∑ t, F t + 1)) :=
  (univ : Finset (Fin a → Fin (∑ t, F t + 1))).filter
      (fun u => Antitone u ∧ ∀ t, 1 ≤ (u t).val ∧ (u t).val ≤ F t)

theorem Wflag_eq_Uset (a : ℕ) (F : Fin a → ℕ) :
    Wflag a F = ∑ u ∈ Uset a F, 2 ^ (univ.image u).card := by
  classical
  unfold Wflag Uset
  congr 1

theorem soot_row_card (la : SP) (a : ℕ) (ha : 0 < a) :
    (SP.SOOTL la [a]).card = ((Uset a (fun i => la.conj (i + 1))).sigma
      (fun u => ((univ.image u).erase (u ⟨0, ha⟩)).powerset)).card := by
  classical
  have hlenB : la.len < ∑ t : Fin a, la.conj (t + 1) + 1 := by
    have h1 : la.conj (0 + 1) ≤ ∑ t : Fin a, la.conj (t + 1) :=
      Finset.single_le_sum (f := fun t : Fin a => la.conj (t.val + 1)) (fun _ _ => Nat.zero_le _)
        (mem_univ ⟨0, ha⟩)
    have h0 : la.conj (0 + 1) = la.len := by simp [SP.conj, SP.f_zero]
    omega
  have hmem : ∀ T, T ∈ SP.SOOTL la [a] ↔ IsMSTP T ∧ ∀ (j : ℕ) (hj : j < [a].get ⟨0, by simp⟩),
      la.len + 1 - la.f j ≤ T.absv ⟨⟨0, by simp⟩, ⟨j, hj⟩⟩ := by
    intro T
    rw [lem_firstrow la [a] (by simp) (by simp) T]
    simp [SP.MSTPL, MSTP]
  have hf : ∀ t : Fin a, la.conj (t + 1) = la.f t := by intro t; simp [SP.conj]
  have hfle : ∀ c, la.f c ≤ la.len := SP.f_le la
  set B := ∑ t : Fin a, la.conj (t + 1) + 1 with hB
  set n := la.len with hn
  let uT : Filling n [a].length (fun i => [a].get i) → Fin a → Fin B :=
    fun T j => ⟨n - (T (rc j)).1.val, by omega⟩
  let ST : Filling n [a].length (fun i => [a].get i) → Finset (Fin B) :=
    fun T => (univ.filter fun j => (T (rc j)).2 = true).image (uT T)
  have hUmem : ∀ u, u ∈ Uset a (fun i => la.conj (i + 1)) ↔
      Antitone u ∧ ∀ t, 1 ≤ (u t).val ∧ (u t).val ≤ la.f t := by
    intro u; simp [Uset, hf]
  let back : (u : Fin a → Fin B) → Finset (Fin B) → u ∈ Uset a (fun i => la.conj (i + 1)) →
      Filling n [a].length (fun i => [a].get i) :=
    fun u S hu c => (⟨n - (u (cj c)).val, by
        have := ((hUmem u).mp hu).2 (cj c); have := hfle (cj c); omega⟩,
      decide (u (cj c) ∈ S ∧ ∀ i < cj c, u i ≠ u (cj c)))
  have back_rc : ∀ u S hu (j : Fin a), back u S hu (rc j) =
      (⟨n - (u j).val, by have := ((hUmem u).mp hu).2 j; have := hfle j; omega⟩,
        decide (u j ∈ S ∧ ∀ i < j, u i ≠ u j)) := by
    intro u S hu j; rfl
  refine Finset.card_bij' (fun T _ => (⟨uT T, ST T⟩ : Σ _ : Fin a → Fin B, Finset (Fin B)))
    (fun p hp => back p.1 p.2 (mem_sigma.mp hp).1) ?hi ?hj ?li ?ri
  case hi =>
    intro T hT
    obtain ⟨hM, hfl⟩ := (hmem T).mp hT
    rw [mem_sigma, hUmem]
    refine ⟨⟨fun i j hij => ?_, fun t => ⟨?_, ?_⟩⟩, ?_⟩
    · show n - (T (rc j)).1.val ≤ n - (T (rc i)).1.val
      have := row_k_le T hM hij; omega
    · show 1 ≤ n - (T (rc t)).1.val
      have := (T (rc t)).1.isLt; omega
    · show n - (T (rc t)).1.val ≤ la.f t
      have := hfl t.val (by simp only [get_single]; exact t.isLt)
      simp only [Filling.absv] at this
      have e : (T ⟨⟨0, by simp⟩, ⟨t.val, by simp only [get_single]; exact t.isLt⟩⟩) = T (rc t) := rfl
      rw [e] at this
      omega
    · rw [mem_powerset]
      intro v hv
      simp only [ST, mem_image, mem_filter, mem_univ, true_and] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      rw [mem_erase]
      refine ⟨fun h => ?_, mem_image_of_mem _ (mem_univ _)⟩
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · have ej : j = ⟨0, ha⟩ := Fin.ext h0
        subst ej
        have := hM.diag ⟨0, by simp⟩ (by simp only [get_single]; exact ha)
        simp only [Filling.pr] at this
        rw [show (T ⟨⟨0, by simp⟩, ⟨0, by simp only [get_single]; exact ha⟩⟩) = T (rc ⟨0, ha⟩) from rfl]
          at this
        rw [this] at hj; exact Bool.false_ne_true hj
      · have h1 := primed_first T hM j hj ⟨0, ha⟩ (Fin.mk_lt_mk.mpr h0)
        have h2 := congrArg Fin.val h
        simp only [uT] at h2
        have := (T (rc j)).1.isLt
        omega
  case hj =>
    intro p hp
    obtain ⟨u, S⟩ := p
    rw [mem_sigma] at hp
    obtain ⟨hu, hS⟩ := hp
    have hu' := (hUmem u).mp hu
    have hb : ∀ (t : ℕ) (ht : t < a), 1 ≤ (u ⟨t, ht⟩).val ∧ (u ⟨t, ht⟩).val ≤ la.f t :=
      fun t ht => hu'.2 ⟨t, ht⟩
    rw [mem_powerset] at hS
    rw [hmem]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i t h
      obtain ⟨i, hi⟩ := i
      have : i = 0 := by simp at hi; omega
      subst this
      have ht : t + 1 < a := by rw [get_single] at h; exact h
      change code ((back u S hu (rc ⟨t, by omega⟩)).1.val + 1) (back u S hu (rc ⟨t, by omega⟩)).2 ≤
        code ((back u S hu (rc ⟨t + 1, ht⟩)).1.val + 1) (back u S hu (rc ⟨t + 1, ht⟩)).2
      rw [back_rc u S hu, back_rc u S hu]
      apply code_mono
      have hanti := hu'.1 (show (⟨t, by omega⟩ : Fin a) ≤ ⟨t + 1, ht⟩ from Fin.mk_le_mk.mpr (by omega))
      have b1 := hb (t) (by omega)
      have b2 := hb (t + 1) (ht)
      have := hfle t
      have := hfle (t + 1)
      have hanti' : (u ⟨t + 1, ht⟩).val ≤ (u ⟨t, by omega⟩).val := hanti
      by_cases heq : u ⟨t + 1, ht⟩ = u ⟨t, by omega⟩
      · right
        refine ⟨by simp only; rw [heq], ?_⟩
        simp only [decide_eq_false_iff_not, not_and, not_forall, not_not]
        intro _
        exact ⟨⟨t, by omega⟩, Fin.mk_lt_mk.mpr (by omega), heq.symm⟩
      · left
        have : (u ⟨t + 1, ht⟩).val ≠ (u ⟨t, by omega⟩).val := fun h => heq (Fin.ext h)
        simp only
        omega
    · intro i i' t t' _ _ h1 _
      exfalso
      have : i'.val < 1 := i'.isLt
      omega
    · intro i t t' ht ht' htt' _ hp'
      obtain ⟨i, hi⟩ := i
      have : i = 0 := by simp at hi; omega
      subst this
      have ht2 : t' < a := by rw [get_single] at ht'; exact ht'
      have ht1 : t < a := by omega
      change (back u S hu (rc ⟨t', ht2⟩)).2 = true at hp'
      rw [back_rc u S hu] at hp'
      simp only [decide_eq_true_eq] at hp'
      change (back u S hu (rc ⟨t, ht1⟩)).1.val + 1 ≠ (back u S hu (rc ⟨t', ht2⟩)).1.val + 1
      rw [back_rc u S hu, back_rc u S hu]
      simp only
      have hne := hp'.2 ⟨t, ht1⟩ (Fin.mk_lt_mk.mpr htt')
      have b1 := hb (t) (ht1)
      have b2 := hb (t') (ht2)
      have := hfle t
      have := hfle t'
      intro h
      apply hne
      apply Fin.ext
      omega
    · intro i i' t t' _ _ hlt _
      exfalso
      have : i'.val < 1 := i'.isLt
      have : i.val < i'.val := hlt
      omega
    · intro i h
      obtain ⟨i, hi⟩ := i
      have : i = 0 := by simp at hi; omega
      subst this
      change (back u S hu (rc ⟨0, ha⟩)).2 = false
      rw [back_rc u S hu]
      simp only [decide_eq_false_iff_not, not_and]
      intro hS0
      exact absurd rfl (mem_erase.mp (hS hS0)).1
    · intro j hj
      have hj' : j < a := by rw [get_single] at hj; exact hj
      change n + 1 - la.f j ≤ (back u S hu (rc ⟨j, hj'⟩)).1.val + 1
      rw [back_rc u S hu]
      simp only
      have := hb (j) (hj')
      have := hfle j
      omega
  case li =>
    intro T hT
    obtain ⟨hM, -⟩ := (hmem T).mp hT
    funext c
    rw [← rc_cj c]
    generalize cj c = j
    simp only
    simp only [back_rc]
    have key : ∀ i j : Fin a, uT T i = uT T j ↔ (T (rc i)).1 = (T (rc j)).1 := by
      intro i j
      have := (T (rc i)).1.isLt
      have := (T (rc j)).1.isLt
      constructor
      · intro h; have := congrArg Fin.val h; simp only [uT] at this; apply Fin.ext; omega
      · intro h; apply Fin.ext; simp only [uT]; rw [h]
    refine Prod.ext ?_ ?_
    · apply Fin.ext; simp only [uT]; have := (T (rc j)).1.isLt; omega
    · simp only
      cases hp : (T (rc j)).2
      · simp only [decide_eq_false_iff_not, not_and]
        intro hm hfirst
        simp only [ST, mem_image, mem_filter, mem_univ, true_and] at hm
        obtain ⟨j', hj', he⟩ := hm
        rw [key] at he
        rcases lt_trichotomy j' j with h | h | h
        · exact hfirst j' h ((key _ _).mpr he)
        · subst h; rw [hp] at hj'; exact Bool.false_ne_true hj'
        · have := primed_first T hM j' hj' j h
          rw [he] at this; omega
      · simp only [decide_eq_true_eq]
        refine ⟨mem_image_of_mem _ (by simp [hp]), fun i hi h => ?_⟩
        have := primed_first T hM j hp i hi
        rw [(key _ _).mp h] at this; omega
  case ri =>
    intro p hp
    obtain ⟨u, S⟩ := p
    rw [mem_sigma] at hp
    obtain ⟨hu, hS⟩ := hp
    have hu' := (hUmem u).mp hu
    rw [mem_powerset] at hS
    have h1 : uT (back u S hu) = u := by
      funext j
      apply Fin.ext
      show n - (back u S hu (rc j)).1.val = (u j).val
      rw [back_rc u S hu]
      simp only
      have := hu'.2 j
      have := hfle j
      omega
    apply Sigma.ext h1
    apply heq_of_eq
    simp only [ST]
    rw [h1]
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and, back_rc, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨hS', _⟩, rfl⟩; exact hS'
    · intro hv
      obtain ⟨i, -, hi⟩ := mem_image.mp (mem_erase.mp (hS hv)).2
      obtain ⟨j, hj, hmin⟩ := (univ.filter fun i => u i = v).exists_min_image (fun i => i)
        ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact hi⟩
      simp only [mem_filter, mem_univ, true_and] at hj hmin
      refine ⟨j, ⟨by rw [hj]; exact hv, fun i' hi' he => ?_⟩, hj⟩
      have := hmin i' (he.trans hj)
      exact absurd hi' (not_lt.mpr this)


end OneRow

/-- **Theorem 14 (thm:onerow).** `W(F_1, …, F_a) = det[Q_{1+i-j}(F_i)]`. -/
theorem thm_onerow (a : ℕ) (F : Fin a → ℕ) (hF : Antitone F) :
    (Wflag a F : ℤ) = (Matrix.of fun i j : Fin a => QF (F i) (1 + i - j)).det := by
  rcases a with _ | n
  · rw [Matrix.det_isEmpty, OneRow.Wflag_eq_Gw, OneRow.Gw_zero]
  · exact OneRow.thm_onerow_succ n F hF

/-- **Corollary 15 (cor:onerow).** `2 R_a(λ) = det[Q_{1+i-j}(λ'_i)]`. -/
theorem cor_onerow (la : SP) (a : ℕ) (ha : 1 ≤ a) :
    2 * (SP.R la a : ℤ) = (Matrix.of fun i j : Fin a => QF (la.conj (i + 1)) (1 + i - j)).det := by
  classical
  rw [← thm_onerow a (fun i => la.conj (i + 1)) (fun i j hij => by
    simp only [SP.conj, Nat.add_sub_cancel]; exact SP.f_anti la hij)]
  simp only [SP.R, if_neg (show a ≠ 0 by omega)]
  rw [OneRow.soot_row_card la a ha, card_sigma, OneRow.Wflag_eq_Uset]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [card_powerset, card_erase_of_mem (mem_image_of_mem _ (mem_univ _))]
  have hpos : 0 < (univ.image u).card := card_pos.mpr ⟨u ⟨0, ha⟩, mem_image_of_mem _ (mem_univ _)⟩
  push_cast
  rw [← pow_succ', Nat.sub_add_cancel hpos]

/-! ## Corollary 16 from the two-path formula `W_explicit`

`cor_tworow` is derived from `W_explicit` (the two-path case of Stembridge's theorem, stated in
`Pfaffian.lean`): a one-row tableau of `SOOT(λ/(a))` whose first entry has row index `≤ s` is a
one-row tableau of `SOOT(λ^{(s)}/(a))`, so the counts by first entry are differences of the
`R_a(λ^{(s)})`, and the double sum telescopes. -/

section TwoRow
variable {ℓ : ℕ} {sh : Fin ℓ → ℕ}

theorem code_succ_le_iff_fu (x y : ℕ) (p q : Bool) :
    code (x + 1) p ≤ code (y + 1) q ↔ x < y ∨ (x = y ∧ (p = true ∨ q = false)) := by
  cases p <;> cases q <;> simp [code] <;> omega

theorem isMSTP_transfer_fu {n n' : ℕ} (T : Filling n ℓ sh) (T' : Filling n' ℓ sh)
    (hpr : ∀ u, (T' u).2 = (T u).2)
    (hlt : ∀ u v, (T' u).1.val < (T' v).1.val ↔ (T u).1.val < (T v).1.val)
    (heq : ∀ u v, (T' u).1.val = (T' v).1.val ↔ (T u).1.val = (T v).1.val)
    (hT : IsMSTP T) : IsMSTP T' := by
  have hcd : ∀ u v, T'.cd u ≤ T'.cd v ↔ T.cd u ≤ T.cd v := by
    intro u v
    simp only [Filling.cd, Filling.absv, Filling.pr]
    rw [code_succ_le_iff_fu, code_succ_le_iff_fu, hlt, heq, hpr, hpr]
  have hab : ∀ u v, T'.absv u = T'.absv v ↔ T.absv u = T.absv v := by
    intro u v
    simp only [Filling.absv]
    have := heq u v
    omega
  have hp : ∀ u, T'.pr u = T.pr u := hpr
  constructor
  · intro i t h; rw [hcd]; exact hT.row_mono i t h
  · intro i i' t t' ht ht' h1 h2; rw [hcd]; exact hT.col_mono i i' t t' ht ht' h1 h2
  · intro i t t' ht ht' htt h1 h2
    rw [hp] at h1 h2
    rw [Ne, hab]; exact hT.primed_row i t t' ht ht' htt h1 h2
  · intro i i' t t' ht ht' hii h1 h2 h3
    rw [hp] at h2 h3
    rw [Ne, hab]; exact hT.unprimed_col i i' t t' ht ht' hii h1 h2 h3
  · intro i h; rw [hp]; exact hT.diag i h


end TwoRow

open Classical in
theorem flag_prod_fu (la : SP) (l : List ℕ) (T : Filling la.len l.length (fun i => l.get i))
    (hT : T ∈ SP.MSTPL la.len l) :
    ∏ u, flagWeight la (T.absv u) (T.pr u) (content u) =
      if (∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u) then 1 else 0 := by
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

theorem mem_sootl_fu (la : SP) (l : List ℕ) (T : Filling la.len l.length (fun i => l.get i)) :
    T ∈ SP.SOOTL la l ↔ IsMSTP T ∧
      ∀ u, T.pr u = false → 0 < (la.toStrictPart.lam (T.r u) : ℤ) - content u := by
  classical
  simp [SP.SOOTL, SOOT, MSTP]

theorem trunc_len_fu (la : SP) (s : ℕ) (hs : s ≤ la.len) : (la.trunc s).len = s := by
  simp only [SP.trunc, SP.len, List.length_take] at hs ⊢
  omega

theorem trunc_part_fu (la : SP) (s j : ℕ) (hj : j < s) : (la.trunc s).part j = la.part j := by
  simp only [SP.trunc, SP.part, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

open Classical in
theorem cum_fu (la : SP) (a s : ℕ) (ha : 0 < a) (hs : s ≤ la.len) :
    (SP.SOOTL (la.trunc s) [a]).card =
      ((SP.SOOTL la [a]).filter fun T => la.len - s ≤ (T (OneRow.rc ⟨0, ha⟩)).1.val).card := by
  have hm := trunc_len_fu la s hs
  have hflag : ∀ k', k' < s → (la.trunc s).toStrictPart.lam ((la.trunc s).len - k') =
      la.toStrictPart.lam (la.len - (k' + (la.len - s))) := by
    intro k' hk
    simp only [SP.toStrictPart]
    rw [hm, trunc_part_fu la s _ (by omega)]
    congr 1; omega
  have hge : ∀ T ∈ (SP.SOOTL la [a]).filter (fun T => la.len - s ≤ (T (OneRow.rc ⟨0, ha⟩)).1.val),
      ∀ u, la.len - s ≤ (T u).1.val := by
    intro T hT u
    rw [mem_filter] at hT
    have hM := ((mem_sootl_fu la [a] T).1 hT.1).1
    have := OneRow.row_k_le T hM (i := ⟨0, ha⟩) (j := OneRow.cj u) (Nat.zero_le _)
    rw [OneRow.rc_cj] at this
    omega
  refine Finset.card_bij'
    (fun T' _ => fun u => (⟨(T' u).1.val + (la.len - s), by have := (T' u).1.isLt; omega⟩, (T' u).2))
    (fun T hT => fun u => (⟨(T u).1.val - (la.len - s), by
      have := hge T hT u; have := (T u).1.isLt; omega⟩, (T u).2)) ?_ ?_ ?_ ?_
  · intro T' hT'
    rw [mem_sootl_fu] at hT'
    rw [mem_filter, mem_sootl_fu]
    refine ⟨⟨isMSTP_transfer_fu T' _ (fun u => rfl)
      (fun u v => by show (T' u).1.val + _ < (T' v).1.val + _ ↔ _; omega)
      (fun u v => by show (T' u).1.val + _ = (T' v).1.val + _ ↔ _; omega) hT'.1, fun u hp => ?_⟩,
      Nat.le_add_left _ _⟩
    have h1 := hT'.2 u hp
    simp only [Filling.r] at h1 ⊢
    rw [hflag _ (by have := (T' u).1.isLt; omega)] at h1
    exact h1
  · intro T hT
    have hT0 := hT
    rw [mem_filter, mem_sootl_fu] at hT0
    rw [mem_sootl_fu]
    refine ⟨isMSTP_transfer_fu T _ (fun u => rfl)
      (fun u v => by
        have := hge T hT u; have := hge T hT v
        show (T u).1.val - _ < (T v).1.val - _ ↔ _; omega)
      (fun u v => by
        have := hge T hT u; have := hge T hT v
        show (T u).1.val - _ = (T v).1.val - _ ↔ _; omega) hT0.1.1, fun u hp => ?_⟩
    have h1 := hT0.1.2 u hp
    simp only [Filling.r] at h1 ⊢
    rw [hflag _ (by have := hge T hT u; have := (T u).1.isLt; omega),
      Nat.sub_add_cancel (hge T hT u)]
    exact h1
  · intro T' _
    funext u
    apply Prod.ext
    · apply Fin.ext; simp
    · rfl
  · intro T hT
    funext u
    apply Prod.ext
    · apply Fin.ext
      show (T u).1.val - (la.len - s) + (la.len - s) = (T u).1.val
      exact Nat.sub_add_cancel (hge T hT u)
    · rfl

open Classical in
theorem pRow_flag_fu (la : SP) (a y : ℕ) (ha : 0 < a) :
    pRow la.len a (flagWeight la) y =
      (((SP.SOOTL la [a]).filter fun T => T.absv (OneRow.rc ⟨0, ha⟩) = y).card : ℤ) := by
  unfold pRow
  rw [Finset.sum_congr rfl (fun T hT => flag_prod_fu la [a] T (Finset.mem_of_mem_filter _ hT)),
    Finset.sum_boole]
  congr 2
  ext T
  simp only [mem_filter, SP.SOOTL, SOOT, SP.MSTPL]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2 ha⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, fun _ => h2⟩, h3⟩

theorem R_cum_fu (la : SP) (a s : ℕ) (ha : 0 < a) (hs : s ≤ la.len) :
    (SP.R (la.trunc s) a : ℤ) =
      ∑ t ∈ Icc 1 s, pRow la.len a (flagWeight la) (la.len + 1 - t) := by
  classical
  rw [SP.R, if_neg (by omega), cum_fu la a s ha hs,
    Finset.card_eq_sum_card_fiberwise (f := fun T => la.len - (T (OneRow.rc ⟨0, ha⟩)).1.val)
      (t := Icc 1 s)]
  · push_cast
    apply sum_congr rfl
    intro t ht
    rw [mem_Icc] at ht
    rw [pRow_flag_fu la a _ ha, Finset.filter_filter]
    congr 2
    apply Finset.filter_congr
    intro T _
    have := (T (OneRow.rc ⟨0, ha⟩)).1.isLt
    simp only [Filling.absv]
    omega
  · intro T hT
    rw [Finset.mem_coe] at hT ⊢
    rw [mem_filter] at hT
    have := (T (OneRow.rc ⟨0, ha⟩)).1.isLt
    simp only [mem_Icc]
    omega

theorem reflect_fu (n : ℕ) (g : ℕ → ℤ) : ∑ y ∈ Icc 1 n, g y = ∑ s ∈ Icc 1 n, g (n + 1 - s) := by
  apply Finset.sum_bij' (fun y _ => n + 1 - y) (fun s _ => n + 1 - s)
  · intro y hy; rw [mem_Icc] at hy ⊢; omega
  · intro y hy; rw [mem_Icc] at hy ⊢; omega
  · intro y hy; rw [mem_Icc] at hy; omega
  · intro y hy; rw [mem_Icc] at hy; omega
  · intro y hy; rw [mem_Icc] at hy; congr 1; omega

theorem wronsk_fu (n : ℕ) (P Q : ℕ → ℤ) :
    ∑ s ∈ Icc 1 n, ∑ s' ∈ Icc 1 n, (if s' < s then P s * Q s' - P s' * Q s else 0) =
      ∑ s ∈ Icc 1 n, ((∑ t ∈ Icc 1 s, P t) * (∑ t ∈ Icc 1 (s - 1), Q t) -
        (∑ t ∈ Icc 1 (s - 1), P t) * (∑ t ∈ Icc 1 s, Q t)) := by
  apply sum_congr rfl
  intro s hs
  rw [mem_Icc] at hs
  have hsplit : ∀ F : ℕ → ℤ, ∑ t ∈ Icc 1 s, F t = ∑ t ∈ Icc 1 (s - 1), F t + F s := by
    intro F
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
  have hin : ∑ s' ∈ Icc 1 n, (if s' < s then P s * Q s' - P s' * Q s else 0) =
      ∑ s' ∈ Icc 1 (s - 1), (P s * Q s' - P s' * Q s) := by
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [mem_filter, mem_Icc]; omega
  rw [hin, hsplit P, hsplit Q, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Corollary 16 (cor:tworow).** Two-row counts are discrete Wronskians of one-row counts. -/
theorem cor_tworow (la : SP) (a b : ℕ) (hab : b < a) (hb : 1 ≤ b) :
    (SP.T la a b : ℤ) = ∑ s ∈ Icc 1 la.len,
      ((SP.R (la.trunc s) a : ℤ) * SP.R (la.trunc (s - 1)) b -
        (SP.R (la.trunc (s - 1)) a : ℤ) * SP.R (la.trunc s) b) := by
  have hT : (SP.T la a b : ℤ) = W la.len [a, b] (flagWeight la) := by
    rw [W_flag_eq_soot]; simp [SP.T, show b ≠ 0 by omega]
  rw [hT, (W_explicit la.len a b hab hb (flagWeight la)).2, reflect_fu]
  have hinner : ∀ s ∈ Icc 1 la.len,
      (∑ y' ∈ Icc 1 la.len, if la.len + 1 - s < y' then
        pRow la.len a (flagWeight la) (la.len + 1 - s) * pRow la.len b (flagWeight la) y' -
          pRow la.len a (flagWeight la) y' * pRow la.len b (flagWeight la) (la.len + 1 - s)
        else 0) =
      ∑ s' ∈ Icc 1 la.len, if s' < s then
        pRow la.len a (flagWeight la) (la.len + 1 - s) *
            pRow la.len b (flagWeight la) (la.len + 1 - s') -
          pRow la.len a (flagWeight la) (la.len + 1 - s') *
            pRow la.len b (flagWeight la) (la.len + 1 - s)
        else 0 := by
    intro s hs
    rw [mem_Icc] at hs
    rw [reflect_fu]
    apply sum_congr rfl
    intro s' hs'
    rw [mem_Icc] at hs'
    exact if_congr (by omega) rfl rfl
  refine (Finset.sum_congr rfl hinner).trans ?_
  refine (wronsk_fu la.len (fun s => pRow la.len a (flagWeight la) (la.len + 1 - s))
    (fun s => pRow la.len b (flagWeight la) (la.len + 1 - s))).trans ?_
  apply sum_congr rfl
  intro s hs
  rw [mem_Icc] at hs
  rw [R_cum_fu la a s (by omega) hs.2, R_cum_fu la b s (by omega) hs.2,
    R_cum_fu la a (s - 1) (by omega) (by omega), R_cum_fu la b (s - 1) (by omega) (by omega)]

/-- `S ⊆ [n+1]` is a union of disjoint consecutive pairs `{s, s+1}`. -/
def IsDomino {N : ℕ} (S : Finset (Fin (N + 1))) : Prop :=
  let L := S.sort (· ≤ ·)
  ∀ k, 2 * k + 1 < L.length → (L.getD (2 * k + 1) 0).val = (L.getD (2 * k) 0).val + 1

/-- The `(n+1) × ℓ'` matrix `X` of Corollary 17 (0-based rows `s`, paper row `s+1`). -/
noncomputable def Xmat (la μ : SP) :
    Matrix (Fin (la.len + 1)) (Fin (padEven μ.parts).length) ℤ :=
  Matrix.of fun s j =>
    if j.val < μ.len then (SP.R (la.trunc (min (s.val + 1) la.len)) (μ.part j) : ℤ)
    else if s.val = la.len then -1 else 0

/-! ### The minor summation formula for the skew tridiagonal matrix -/

/-- The skew tridiagonal kernel: `J(u, u+1) = 1 = -J(u+1, u)`. -/
def Jt_cf (u v : ℕ) : ℤ := if v = u + 1 then 1 else if u = v + 1 then -1 else 0

/-- The difference matrix: `L(x, u) = [x = u] - [x = u + 1]`. -/
def Lc_cf {N : ℕ} (x : Fin N) (u : ℕ) : ℤ :=
  if x.val = u then 1 else if x.val = u + 1 then -1 else 0

theorem pf_neg_cf (A : ℕ → ℕ → ℤ) : ∀ (m : ℕ) (l : List ℕ), l.length = 2 * m →
    pf (fun a b => -A a b) l = (-1) ^ m * pf A l := by
  intro m
  induction m with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [pf]
  | succ m ih =>
    intro l hl
    match l with
    | [] => simp at hl
    | [a] => simp at hl; omega
    | a :: b :: rest =>
      rw [pf_cons_cons_pf, pf_cons_cons_pf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih _ (by rw [List.length_eraseIdx_of_lt j.2]; simp at hl ⊢; omega)]
      ring

open Classical in
/-- The Pfaffian of the tridiagonal kernel on a strictly increasing tuple is `1` if the tuple
  splits into consecutive pairs, and `0` otherwise. -/
theorem pf_Jt_sorted_cf (hn : ℕ → ℕ) : ∀ (m : ℕ) (l : List ℕ), l.length = 2 * m →
    l.Pairwise (fun a b => hn a < hn b) →
    pf (fun i j => Jt_cf (hn i) (hn j)) l =
      if (∀ k, 2 * k + 1 < l.length → hn (l.getD (2 * k + 1) 0) = hn (l.getD (2 * k) 0) + 1)
        then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [pf]
  | succ m ih =>
    intro l hl hp
    match l with
    | [] => simp at hl
    | [a] => simp at hl; omega
    | a :: b :: rest =>
      rw [List.pairwise_cons, List.pairwise_cons] at hp
      obtain ⟨ha, hb, hrest⟩ := hp
      have hlen : rest.length = 2 * m := by simp at hl; omega
      rw [pf_cons_cons_pf]
      have hsum : ∑ j : Fin (b :: rest).length, (-1 : ℤ) ^ (j : ℕ) *
            Jt_cf (hn a) (hn ((b :: rest).get j)) *
              pf (fun i j => Jt_cf (hn i) (hn j)) ((b :: rest).eraseIdx j) =
          Jt_cf (hn a) (hn b) * pf (fun i j => Jt_cf (hn i) (hn j)) rest := by
        rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin (b :: rest).length)]
        · simp
        · intro j _ hj
          have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          have hmem : (b :: rest).get j ∈ rest := by
            obtain ⟨j, hjl⟩ := j
            cases j with
            | zero => exact absurd rfl hj0
            | succ j => exact List.getElem_mem _
          have h1 := hb _ hmem
          have h2 := ha b (List.mem_cons_self)
          have : Jt_cf (hn a) (hn ((b :: rest).get j)) = 0 := by
            unfold Jt_cf; split_ifs <;> omega
          rw [this]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ih rest hlen hrest]
      have h2 := ha b (List.mem_cons_self)
      have hiff : (∀ k, 2 * k + 1 < (a :: b :: rest).length →
            hn ((a :: b :: rest).getD (2 * k + 1) 0) = hn ((a :: b :: rest).getD (2 * k) 0) + 1) ↔
          (hn b = hn a + 1 ∧ ∀ k, 2 * k + 1 < rest.length →
            hn (rest.getD (2 * k + 1) 0) = hn (rest.getD (2 * k) 0) + 1) := by
        constructor
        · intro h
          refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
          have := h (k + 1) (by simp; omega)
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
            show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at this
          simpa using this
        · rintro ⟨h0, h⟩ k hk
          cases k with
          | zero => simpa using h0
          | succ k =>
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
              show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
            simpa using h k (by simp at hk; omega)
      by_cases hc : hn b = hn a + 1
      · have hJ : Jt_cf (hn a) (hn b) = 1 := by unfold Jt_cf; rw [ite_eq_left hc]
        rw [hJ, one_mul]
        exact if_congr (by rw [hiff]; simp [hc]) rfl rfl
      · have hJ : Jt_cf (hn a) (hn b) = 0 := by unfold Jt_cf; split_ifs <;> omega
        rw [hJ, zero_mul, ite_eq_right (fun h => hc (hiff.mp h).1)]

theorem sum_Lc_cf {N : ℕ} (f : ℕ → ℤ) (u : ℕ) (hu : u < N) :
    ∑ x : Fin N, f x * Lc_cf x u = f u - (if u + 1 < N then f (u + 1) else 0) := by
  have h : ∀ x : Fin N, f x * Lc_cf x u =
      (if (x : ℕ) = u then f x else 0) - (if (x : ℕ) = u + 1 then f x else 0) := by
    intro x; unfold Lc_cf; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun x => if x = u then f x else 0) N,
    Fin.sum_univ_eq_sum_range (fun x => if x = u + 1 then f x else 0) N,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hu]

theorem kernel_cf {N : ℕ} (u v : ℕ) (hu : u < N) (hv : v < N) :
    ∑ x : Fin N, ∑ y : Fin N, (sgn_pf x y : ℤ) * Lc_cf x u * Lc_cf y v = Jt_cf u v := by
  have h1 : ∀ x : Fin N, ∑ y : Fin N, (sgn_pf x y : ℤ) * Lc_cf x u * Lc_cf y v =
      (sgn_pf x v - (if v + 1 < N then sgn_pf x (v + 1) else 0)) * Lc_cf x u := by
    intro x
    rw [← sum_Lc_cf (fun y => sgn_pf x y) v hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun x _ => h1 x,
    sum_Lc_cf (fun x => sgn_pf x v - (if v + 1 < N then sgn_pf x (v + 1) else 0)) u hu]
  unfold sgn_pf Jt_cf
  split_ifs <;> omega

theorem sum4_comm_cf {α : Type*} [Fintype α] (t : α → α → α → α → ℤ) :
    ∑ x, ∑ y, ∑ u, ∑ v, t x y u v = ∑ u, ∑ v, ∑ x, ∑ y, t x y u v := by
  calc ∑ x, ∑ y, ∑ u, ∑ v, t x y u v
      = ∑ x, ∑ u, ∑ y, ∑ v, t x y u v := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ y, ∑ v, t x y u v := Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ v, ∑ y, t x y u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ x, ∑ y, t x y u v := Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- `(L Y)ᵀ K (L Y) = Yᵀ J Y`: the sign kernel on differences is the tridiagonal kernel. -/
theorem Qf_Lc_cf {N : ℕ} (Y : ℕ → Fin N → ℤ) (i j : ℕ) :
    Qf_pf N (fun i x => ∑ u : Fin N, Lc_cf x u * Y i u) i j =
      ∑ u : Fin N, ∑ v : Fin N, Jt_cf u v * Y i u * Y j v := by
  unfold Qf_pf
  trans ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ v : Fin N,
      (sgn_pf x y : ℤ) * Lc_cf x u * Lc_cf y v * Y i u * Y j v
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Int.cast_id, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  · rw [sum4_comm_cf]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← kernel_cf u v u.2 v.2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]

/-- `λ(h) = ∑_g ε(g) ∏_t L(g_t, h_t)`. -/
def lam_cf {N k : ℕ} (h : Fin k → Fin N) : ℤ :=
  ∑ g : Fin k → Fin N, eps_pf (List.ofFn fun t => (g t : ℕ)) * ∏ t, Lc_cf (g t) (h t)

theorem lam_perm_cf {N k : ℕ} (h : Fin k → Fin N) (σ : Equiv.Perm (Fin k)) :
    lam_cf (h ∘ σ) = (Equiv.Perm.sign σ : ℤ) * lam_cf h := by
  unfold lam_cf
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin N))) _ _ fun g => ?_
  have h1 : (fun t => ((Equiv.arrowCongr σ (Equiv.refl (Fin N)) g t : Fin N) : ℕ)) =
      (fun t => (g t : ℕ)) ∘ (σ.symm : Equiv.Perm (Fin k)) := by
    funext t; simp [Equiv.arrowCongr]
  have h2 : ∏ t, Lc_cf (Equiv.arrowCongr σ (Equiv.refl (Fin N)) g t) (h t) =
      ∏ t, Lc_cf (g t) ((h ∘ σ) t) := by
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [Equiv.arrowCongr]
  rw [h1, eps_pf_perm, h2, Equiv.Perm.sign_symm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;> simp

theorem lam_eq_zero_cf {N k : ℕ} (h : Fin k → Fin N) {i j : Fin k} (hij : i ≠ j)
    (he : h i = h j) : lam_cf h = 0 := by
  have h1 := lam_perm_cf h (Equiv.swap i j)
  have h2 : h ∘ Equiv.swap i j = h := by
    funext t
    simp only [Function.comp_apply]
    rcases eq_or_ne t i with rfl | hti
    · rw [Equiv.swap_apply_left, he]
    rcases eq_or_ne t j with rfl | htj
    · rw [Equiv.swap_apply_right, he]
    · rw [Equiv.swap_apply_of_ne_of_ne hti htj]
  rw [h2, Equiv.Perm.sign_swap hij] at h1
  simp at h1
  omega

/-- `λ(h)` is the Pfaffian of the tridiagonal kernel on the tuple `h`. -/
theorem lam_eq_pf_cf {N k : ℕ} (hk : k % 2 = 0) (h : Fin k → Fin N) (hn : ℕ → ℕ)
    (hlt : ∀ i, hn i < N) (hh : ∀ t : Fin k, hn t = h t) :
    lam_cf h = pf (fun i j => Jt_cf (hn i) (hn j)) (List.range k) := by
  have hQ : Qf_pf N (fun i x => Lc_cf x (hn i)) = fun i j => Jt_cf (hn i) (hn j) := by
    funext i j
    unfold Qf_pf
    simp only [Int.cast_id]
    exact kernel_cf _ _ (hlt i) (hlt j)
  rw [← hQ, pf_Qf_pf N _ k (List.range k) List.length_range hk,
    Gf_pf_len N _ _ (List.length_range (n := k))]
  unfold lam_cf
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Int.cast_id]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range, hh]

open Classical in
/-- An alternating function of row tuples, summed against the entries of `X`, gives a sum of
  maximal minors of `X`. -/
theorem alt_sum_det_cf {N k : ℕ} (c : (Fin k → Fin N) → ℤ)
    (hperm : ∀ h (σ : Equiv.Perm (Fin k)), c (h ∘ σ) = (Equiv.Perm.sign σ : ℤ) * c h)
    (hzero : ∀ h, ¬ Function.Injective h → c h = 0)
    (X : Matrix (Fin N) (Fin k) ℤ) :
    ∑ h : Fin k → Fin N, c h * ∏ t, X (h t) t =
      ∑ S : {S : Finset (Fin N) // S.card = k},
        c (S.1.orderEmbOfFin S.2) * (X.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  set F : (Fin k → Fin N) → ℤ := fun h => c h * ∏ t, X (h t) t with hF
  set G : Finset (Fin N) → ℤ := fun S =>
    if hS : S.card = k then
      c (S.orderEmbOfFin hS) * (X.submatrix (S.orderEmbOfFin hS) id).det else 0 with hG
  have hR : ∑ S : {S : Finset (Fin N) // S.card = k},
        c (S.1.orderEmbOfFin S.2) * (X.submatrix (S.1.orderEmbOfFin S.2) id).det =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)), G S := by
    rw [Finset.sum_subtype (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
      (p := fun S => S.card = k) (fun S => by simp) G]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hG]
    simp only
    rw [dite_eq_left S.2]
  rw [hR]
  have hL : ∑ h : Fin k → Fin N, F h =
      ∑ h ∈ Finset.univ.filter (fun h : Fin k → Fin N => Function.Injective h), F h := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hi
    · rfl
    · rw [hF]; simp only; rw [hzero h hi, zero_mul]
  rw [hL, ← Finset.sum_fiberwise_of_maps_to
    (g := fun h : Fin k → Fin N => Finset.univ.image h)
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (fun h hh => by
      rw [Finset.mem_filter] at hh
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ hh.2, Finset.card_univ, Fintype.card_fin]⟩)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hmemS : ∀ x, x ∈ S ↔ ∃ t, S.orderEmbOfFin hSk t = x := by
    intro x
    constructor
    · intro hx
      have h0 : x ∈ Set.range (S.orderEmbOfFin hSk) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact h0
    · rintro ⟨t, rfl⟩
      exact Finset.orderEmbOfFin_mem S hSk t
  rw [hG]
  simp only
  rw [dite_eq_left hSk, Matrix.det_apply', Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun σ _ => (S.orderEmbOfFin hSk) ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, (S.orderEmbOfFin hSk).injective.comp σ.injective⟩, ?_⟩
    ext x
    rw [hmemS, Finset.mem_image]
    constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨σ t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨σ.symm t, Finset.mem_univ _, by simp⟩
  · intro σ _ σ' _ he
    ext t
    have := congrFun he t
    exact congrArg Fin.val ((S.orderEmbOfFin hSk).injective this)
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_filter] at hh
    obtain ⟨⟨-, hinj⟩, himg⟩ := hh
    have hmem : ∀ t, h t ∈ S := fun t => by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hfinj : Function.Injective
        (fun t => (S.orderIsoOfFin hSk).symm ⟨h t, hmem t⟩) := by
      intro t t' he
      have := (S.orderIsoOfFin hSk).symm.injective he
      exact hinj (congrArg Subtype.val this)
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfinj), Finset.mem_univ _, ?_⟩
    funext t
    simp only [Function.comp_apply, Equiv.ofBijective_apply]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · intro σ _
    rw [hF]
    simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [hperm]
    simp only [Int.cast_id]
    ring

open Classical in
/-- **Minor summation for the skew tridiagonal matrix** (the case of the Ishikawa–Wakayama
  formula `Pf(Xᵀ J X) = ∑_S Pf(J_S) det X_S` used in Corollary (closed)): for an `(M+1) × k`
  matrix `X` with `k` even, `Pf[-(Xᵀ J X)_{ij}] = (-1)^{k/2} ∑_S det X_S`, summed over the
  `k`-sets `S` of rows that split into consecutive pairs. -/
theorem minor_sum_tridiag_cf {M k : ℕ} (hk : k % 2 = 0) (X : Matrix (Fin (M + 1)) (Fin k) ℤ)
    (Xn : ℕ → Fin (M + 1) → ℤ) (hXn : ∀ (t : Fin k) (u : Fin (M + 1)), Xn t u = X u t) :
    pf (fun i j => -∑ u : Fin (M + 1), ∑ v : Fin (M + 1), Jt_cf u v * Xn i u * Xn j v)
        (List.range k) =
      (-1) ^ (k / 2) * ∑ S : {S : Finset (Fin (M + 1)) // S.card = k ∧ IsDomino S},
        (X.submatrix (S.1.orderEmbOfFin S.2.1) id).det := by
  rw [pf_neg_cf _ (k / 2) (List.range k) (by rw [List.length_range]; omega)]
  congr 1
  have hB : (fun i j => ∑ u : Fin (M + 1), ∑ v : Fin (M + 1), Jt_cf u v * Xn i u * Xn j v) =
      Qf_pf (M + 1) (fun i x => ∑ u : Fin (M + 1), Lc_cf x u * Xn i u) :=
    funext fun i => funext fun j => (Qf_Lc_cf Xn i j).symm
  rw [hB, pf_Qf_pf (M + 1) _ k (List.range k) List.length_range hk,
    Gf_pf_len (M + 1) _ _ (List.length_range (n := k))]
  -- expand the products of sums
  have h1 : ∀ g : Fin k → Fin (M + 1),
      ((eps_pf (List.ofFn fun t => (g t : ℕ)) : ℤ) : ℤ) *
        ∏ t : Fin k, ∑ u : Fin (M + 1), Lc_cf (g t) u * Xn ((List.range k).getD t 0) u =
      ∑ h : Fin k → Fin (M + 1), (eps_pf (List.ofFn fun t => (g t : ℕ)) *
        ∏ t, Lc_cf (g t) (h t)) * ∏ t, X (h t) t := by
    intro g
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range, hXn]
  simp only [Int.cast_id]
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_comm]
  have h2 : ∀ h : Fin k → Fin (M + 1),
      ∑ g : Fin k → Fin (M + 1), (eps_pf (List.ofFn fun t => (g t : ℕ)) *
        ∏ t, Lc_cf (g t) (h t)) * ∏ t, X (h t) t = lam_cf h * ∏ t, X (h t) t := by
    intro h; unfold lam_cf; rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun h _ => h2 h,
    alt_sum_det_cf lam_cf lam_perm_cf (fun h hh => by
      rw [Function.Injective] at hh
      push Not at hh
      obtain ⟨i, j, he, hij⟩ := hh
      exact lam_eq_zero_cf h hij he) X]
  -- evaluate `λ` on increasing tuples
  have h3 : ∀ S : {S : Finset (Fin (M + 1)) // S.card = k},
      lam_cf (S.1.orderEmbOfFin S.2) = if IsDomino S.1 then 1 else 0 := by
    intro S
    obtain ⟨S, hS⟩ := S
    simp only
    set hn : ℕ → ℕ := fun i => if hi : i < k then (S.orderEmbOfFin hS ⟨i, hi⟩ : ℕ) else 0
      with hhn
    have hlt : ∀ i, hn i < M + 1 := by
      intro i; rw [hhn]; simp only; split_ifs
      · exact (S.orderEmbOfFin hS _).2
      · omega
    have hval : ∀ (i : ℕ) (hi : i < k), hn i = (S.orderEmbOfFin hS ⟨i, hi⟩ : ℕ) := by
      intro i hi; rw [hhn]; simp only; rw [dite_eq_left hi]
    rw [lam_eq_pf_cf hk _ hn hlt (fun t => hval t t.2),
      pf_Jt_sorted_cf hn (k / 2) (List.range k) (by rw [List.length_range]; omega) (by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_range] at hi hj
        simp only [List.getElem_range]
        rw [hval i hi, hval j hj]
        exact (S.orderEmbOfFin hS).strictMono (by exact hij))]
    refine if_congr ?_ rfl rfl
    unfold IsDomino
    simp only [List.length_range, Finset.length_sort, hS]
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_range, List.getElem_range, hval _ hq, hval _ (by omega),
      List.getD_eq_getElem _ _ (by rw [Finset.length_sort, hS]; exact hq),
      List.getD_eq_getElem _ _ (by rw [Finset.length_sort, hS]; omega),
      Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl
  rw [Finset.sum_congr rfl fun S _ => by rw [h3 S]]
  -- restrict the sum to the domino sets
  set G : Finset (Fin (M + 1)) → ℤ := fun S =>
    if hS : S.card = k then (X.submatrix (S.orderEmbOfFin hS) id).det else 0 with hG
  rw [← Finset.sum_subtype (Finset.powersetCard k (Finset.univ : Finset (Fin (M + 1))))
      (p := fun S => S.card = k) (fun S => by simp)
      (fun S => (if IsDomino S then (1 : ℤ) else 0) * G S) |>.trans (Finset.sum_congr rfl
        fun S _ => by rw [hG]; simp only; rw [dite_eq_left S.2]),
    ← Finset.sum_subtype ((Finset.powersetCard k (Finset.univ : Finset (Fin (M + 1)))).filter
        fun S => IsDomino S)
      (p := fun S => S.card = k ∧ IsDomino S) (fun S => by simp) G |>.trans (Finset.sum_congr rfl
        fun S _ => by rw [hG]; simp only; rw [dite_eq_left S.2.1]),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp

theorem sum_shift_cf {n : ℕ} (A B : ℕ → ℤ) :
    ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), (if (v : ℕ) = u + 1 then A u * B v else 0) =
      ∑ s ∈ range n, A s * B (s + 1) := by
  have h1 : ∀ u : Fin (n + 1), ∑ v : Fin (n + 1), (if (v : ℕ) = u + 1 then A u * B v else 0) =
      if (u : ℕ) + 1 ∈ range (n + 1) then A u * B (u + 1) else 0 := by
    intro u
    rw [Fin.sum_univ_eq_sum_range (fun v => if v = (u : ℕ) + 1 then A u * B v else 0) (n + 1),
      Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl fun u _ => h1 u,
    Fin.sum_univ_eq_sum_range (fun u => if u + 1 ∈ range (n + 1) then A u * B (u + 1) else 0)
      (n + 1), Finset.sum_range_succ, ite_eq_right (by simp), add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ite_eq_left (by rw [mem_range] at hs ⊢; omega)]

theorem sum_Jt_cf {n : ℕ} (A B : ℕ → ℤ) :
    ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), Jt_cf u v * A u * B v =
      ∑ s ∈ range n, (A s * B (s + 1) - A (s + 1) * B s) := by
  have h1 : ∀ u v : Fin (n + 1), Jt_cf u v * A u * B v =
      (if (v : ℕ) = u + 1 then A u * B v else 0) -
        (if (u : ℕ) = v + 1 then B v * A u else 0) := by
    intro u v; unfold Jt_cf; split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v]
  simp only [Finset.sum_sub_distrib]
  rw [sum_shift_cf A B, Finset.sum_comm, sum_shift_cf B A]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem sum_Icc_one_cf (g : ℕ → ℤ) : ∀ N : ℕ, ∑ s ∈ Icc 1 N, g s = ∑ s ∈ range N, g (s + 1)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, sum_Icc_one_cf g N]

theorem trunc_self_cf (la : SP) : la.trunc la.len = la := by
  cases la
  simp [SP.trunc, SP.len]

theorem padEven_getD_cf (μ : SP) (i : ℕ) (hi : i < μ.len) :
    (padEven μ.parts).getD i 0 = μ.part i := by
  unfold padEven SP.part
  split_ifs
  · rw [List.getD_append _ _ _ _ hi]
  · rfl

theorem padEven_len_cf (μ : SP) :
    (padEven μ.parts).length = μ.len ∨
      ((padEven μ.parts).length = μ.len + 1 ∧ (padEven μ.parts).getD μ.len 0 = 0) := by
  unfold padEven SP.len
  split_ifs
  · right; simp
  · left; rfl

/-- The entries of the Pfaffian of Corollary (closed) are `-(Xᵀ J X)_{ij}`: this is
  Corollary (tworow) for two real columns, and `T_{a,0} = R_a(λ)` against the phantom column. -/
theorem Xmat_entry_cf (la μ : SP) (h : μ.Subset la) (i j : ℕ) (hij : i < j)
    (hj : j < (padEven μ.parts).length) :
    (SP.T la ((padEven μ.parts).getD i 0) ((padEven μ.parts).getD j 0) : ℤ) =
      -∑ u : Fin (la.len + 1), ∑ v : Fin (la.len + 1),
        Jt_cf u v * Xmat la μ u ⟨i, by omega⟩ * Xmat la μ v ⟨j, hj⟩ := by
  have hjl : j ≤ μ.len := by rcases padEven_len_cf μ with h1 | ⟨h1, -⟩ <;> omega
  have hi : i < μ.len := by omega
  obtain ⟨m, hm⟩ : ∃ m, la.len = m + 1 := ⟨la.len - 1, by have := h.1; omega⟩
  set a := μ.part i with ha
  have hapos : 0 < a := μ.pos _ (by
    rw [ha]; unfold SP.part
    rw [List.getD_eq_getElem _ _ (by unfold SP.len at hi; exact hi)]
    exact List.getElem_mem _)
  set Ra : ℕ → ℤ := fun s => (SP.R (la.trunc s) a : ℤ) with hRa
  have hRa0 : Ra 0 = 0 := by
    rw [hRa]; simp only; rw [R_cum_fu la a 0 hapos (Nat.zero_le _)]; simp
  set A : ℕ → ℤ := fun s => Ra (min (s + 1) la.len) with hA
  have hXi : ∀ u : Fin (la.len + 1), Xmat la μ u ⟨i, by omega⟩ = A u := by
    intro u
    simp only [Xmat, Matrix.of_apply, hA, hRa]
    rw [ite_eq_left hi]
  rw [padEven_getD_cf μ i hi]
  by_cases hjl' : j < μ.len
  · -- two real columns
    set b := μ.part j with hb
    have hbpos : 0 < b := μ.pos _ (by
      rw [hb]; unfold SP.part
      rw [List.getD_eq_getElem _ _ (by unfold SP.len at hjl'; exact hjl')]
      exact List.getElem_mem _)
    have hab : b < a := SP.part_lt μ hij hjl'
    set Rb : ℕ → ℤ := fun s => (SP.R (la.trunc s) b : ℤ) with hRb
    have hRb0 : Rb 0 = 0 := by
      rw [hRb]; simp only; rw [R_cum_fu la b 0 hbpos (Nat.zero_le _)]; simp
    set B : ℕ → ℤ := fun s => Rb (min (s + 1) la.len) with hB
    have hXj : ∀ v : Fin (la.len + 1), Xmat la μ v ⟨j, hj⟩ = B v := by
      intro v
      simp only [Xmat, Matrix.of_apply, hB, hRb]
      rw [ite_eq_left hjl']
    rw [padEven_getD_cf μ j hjl', cor_tworow la a b hab hbpos,
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hXi u, hXj v],
      sum_Jt_cf A B, hm,
      sum_Icc_one_cf (fun s => Ra s * Rb (s - 1) - Ra (s - 1) * Rb s) (m + 1),
      Finset.sum_range_succ', Finset.sum_range_succ]
    have hlast : A m * B (m + 1) - A (m + 1) * B m = 0 := by
      simp only [hA, hB, hm]
      rw [show min (m + 1) (m + 1) = m + 1 by simp, show min (m + 1 + 1) (m + 1) = m + 1 by simp]
      ring
    rw [hlast, add_zero]
    simp only [Nat.add_sub_cancel, Nat.zero_add, Nat.sub_self, hRa0, hRb0, mul_zero, zero_mul,
      sub_zero, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    simp only [hA, hB, hm]
    rw [show min (s + 1) (m + 1) = s + 1 by omega, show min (s + 1 + 1) (m + 1) = s + 1 + 1 by omega]
    ring
  · -- a real column against the phantom column
    have hjeq : j = μ.len := by omega
    have hp0 : (padEven μ.parts).getD j 0 = 0 := by
      rcases padEven_len_cf μ with h1 | ⟨-, h2⟩
      · omega
      · rw [hjeq]; exact h2
    set B : ℕ → ℤ := fun s => if s = la.len then -1 else 0 with hB
    have hXj : ∀ v : Fin (la.len + 1), Xmat la μ v ⟨j, hj⟩ = B v := by
      intro v
      simp only [Xmat, Matrix.of_apply, hB]
      rw [ite_eq_right hjl']
    rw [hp0, Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hXi u, hXj v],
      sum_Jt_cf A B, hm, Finset.sum_range_succ]
    have hrest : ∑ s ∈ range m, (A s * B (s + 1) - A (s + 1) * B s) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [mem_range] at hs
      simp only [hB, hm]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    have hlast : A m * B (m + 1) - A (m + 1) * B m = -Ra la.len := by
      simp only [hA, hB, hm]
      simp
    rw [hrest, hlast, zero_add, neg_neg, hRa]
    simp only
    rw [trunc_self_cf]
    unfold SP.T
    rw [ite_eq_left rfl]

open Classical in
/-- **Corollary (closed), minor-summation form.** Proved from `cor_pf`, `cor_tworow` and the
  minor summation formula for the skew tridiagonal matrix (`minor_sum_tridiag_cf`). -/
theorem cor_closed_minor (la μ : SP) (h : μ.Subset la) :
    (SP.sootCard la μ : ℤ) = (-1) ^ ((padEven μ.parts).length / 2) *
        ∑ S : {S : Finset (Fin (la.len + 1)) //
            S.card = (padEven μ.parts).length ∧ IsDomino S},
          ((Xmat la μ).submatrix (S.1.orderEmbOfFin S.2.1) id).det := by
  set Xn : ℕ → Fin (la.len + 1) → ℤ := fun i u =>
    if hi : i < (padEven μ.parts).length then Xmat la μ u ⟨i, hi⟩ else 0 with hXn
  rw [cor_pf la μ h]
  unfold pfParts
  simp only
  rw [PathPf.pf_congr_pf _ (fun i j => -∑ u : Fin (la.len + 1), ∑ v : Fin (la.len + 1),
      Jt_cf u v * Xn i u * Xn j v) _ _ rfl (by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range] at hi hj
      simp only [List.getElem_range]
      rw [Xmat_entry_cf la μ h i j hij hj]
      simp only [hXn, hi, hj, ↓reduceDIte]),
    minor_sum_tridiag_cf (PathPf.padEven_even_pf _) (Xmat la μ) Xn (fun t u => by
      rw [hXn]; simp only; rw [dite_eq_left t.2])]

open Classical in
/-- **Corollary 17 (cor:closed).** Pfaffian form and minor-summation form. The Pfaffian form is
  `cor_pf` (Theorem (Pfaffian)); the minor-summation form is `cor_closed_minor`, where the needed
  case of the Ishikawa–Wakayama formula is proved (`minor_sum_tridiag_cf`). -/
theorem cor_closed (la μ : SP) (h : μ.Subset la) :
    (SP.sootCard la μ : ℤ) = pfParts (fun a b => (SP.T la a b : ℤ)) μ.parts ∧
      (SP.sootCard la μ : ℤ) = (-1) ^ ((padEven μ.parts).length / 2) *
        ∑ S : {S : Finset (Fin (la.len + 1)) //
            S.card = (padEven μ.parts).length ∧ IsDomino S},
          ((Xmat la μ).submatrix (S.1.orderEmbOfFin S.2.1) id).det :=
  ⟨cor_pf la μ h, cor_closed_minor la μ h⟩

end ShiftedOOF

#print axioms ShiftedOOF.cor_tworow
#print axioms ShiftedOOF.cor_closed
