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

/-- **Theorem 14 (thm:onerow).** `W(F_1, …, F_a) = det[Q_{1+i-j}(F_i)]`. -/
theorem thm_onerow (a : ℕ) (F : Fin a → ℕ) (hF : Antitone F) :
    (Wflag a F : ℤ) = (Matrix.of fun i j : Fin a => QF (F i) (1 + i - j)).det := by
  sorry

/-- **Corollary 15 (cor:onerow).** `2 R_a(λ) = det[Q_{1+i-j}(λ'_i)]`. -/
theorem cor_onerow (la : SP) (a : ℕ) (ha : 1 ≤ a) :
    2 * (SP.R la a : ℤ) = (Matrix.of fun i j : Fin a => QF (la.conj (i + 1)) (1 + i - j)).det := by
  sorry

/-- **Corollary 16 (cor:tworow).** Two-row counts are discrete Wronskians of one-row counts. -/
theorem cor_tworow (la : SP) (a b : ℕ) (hab : b < a) (hb : 1 ≤ b) :
    (SP.T la a b : ℤ) = ∑ s ∈ Icc 1 la.len,
      ((SP.R (la.trunc s) a : ℤ) * SP.R (la.trunc (s - 1)) b -
        (SP.R (la.trunc (s - 1)) a : ℤ) * SP.R (la.trunc s) b) := by
  sorry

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

open Classical in
/-- **Corollary 17 (cor:closed).** Pfaffian form and minor-summation form. -/
theorem cor_closed (la μ : SP) (h : μ.Subset la) :
    (SP.sootCard la μ : ℤ) = pfParts (fun a b => (SP.T la a b : ℤ)) μ.parts ∧
      (SP.sootCard la μ : ℤ) = (-1) ^ ((padEven μ.parts).length / 2) *
        ∑ S : {S : Finset (Fin (la.len + 1)) //
            S.card = (padEven μ.parts).length ∧ IsDomino S},
          ((Xmat la μ).submatrix (S.1.orderEmbOfFin S.2.1) id).det := by
  sorry

end ShiftedOOF
