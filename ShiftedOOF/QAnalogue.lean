import ShiftedOOF.Ivanov
import ShiftedOOF.MultiVar

set_option linter.style.header false

/-!
# §8.5. The shifted `q`-analogue and the content-multivariate `K`-theoretic OOF

Theorem (thm:q), Lemmas collapse, GBvalue, Kchev, point, rpprec, hookrows, the corollary,
Theorem (thm:qmulti).

Shapes `μ` enter as lists of parts (so that `μ ∪ A` needs no strictness proof);
`rppL la l` is the generating function of reverse plane partitions of `λ/l`.
-/

namespace ShiftedOOF

open Finset PowerSeries

/-! ## Reverse plane partitions -/

/-- Cells of `λ/l` for a list shape `l`. -/
def skewCellsL (la : SP) (l : List ℕ) : Finset (ℕ × ℕ) :=
  (SP.cells la).filter fun u => l.getD u.1 0 ≤ u.2

/-- `π` is a reverse plane partition of `λ/l`: weakly increasing along rows and down columns
  (right neighbour `(i, t+1)`, lower neighbour `(i+1, t-1)`). -/
def IsRPP (la : SP) (l : List ℕ) (π : skewCellsL la l → ℕ) : Prop :=
  (∀ u v : skewCellsL la l, v.1.1 = u.1.1 → v.1.2 = u.1.2 + 1 → π u ≤ π v) ∧
  (∀ u v : skewCellsL la l, v.1.1 = u.1.1 + 1 → v.1.2 + 1 = u.1.2 → π u ≤ π v)

open Classical in
/-- `rpp_{λ/l}(q) = ∑_π q^{|π|}`. -/
noncomputable def rppL (la : SP) (l : List ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    (Fintype.card {π : skewCellsL la l → Fin (k + 1) //
      IsRPP la l (fun u => (π u).val) ∧ ∑ u, (π u).val = k} : ℚ)

/-! ## The weights `w(u, x)`, the sets `I_T(u)` and `p(T)` -/

variable {n ℓ : ℕ} {μf : Fin ℓ → ℕ}

/-- Position of a letter `(k, p) : Fin n × Bool` in `1' < 1 < 2' < ⋯`. -/
def lcode (x : Fin n × Bool) : ℕ := code (x.1.val + 1) x.2

/-- `L(x) = λ_{n+1-|x|}`. -/
def Lof (la : SP) (x : Fin la.len × Bool) : ℕ := la.toStrictPart.lam (la.len - x.1.val)

/-- `w(u, k) = λ_{n+1-k} - c(u)`, `w(u, k') = λ_{n+1-k} + c(u)`. -/
def wq (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (u : Cell ℓ μf) (x : Fin la.len × Bool) : ℤ :=
  if x.2 then (Lof la x : ℤ) + content u else (Lof la x : ℤ) - content u

open Classical in
/-- `I_T(u)`: letters `x` with `m_T(u) ≤ x ≤ T(u)` (unprimed on the diagonal), where `m_T(u)` is
  the least letter that may replace `T(u)` keeping a `P`-tableau. -/
noncomputable def ISet (T : Filling n ℓ μf) (u : Cell ℓ μf) : Finset (Fin n × Bool) :=
  let repl := univ.filter fun x => lcode x ≤ lcode (T u) ∧ IsMSTP (Function.update T u x)
  let m := ((repl.image lcode).min).untopD (lcode (T u))
  univ.filter fun x => m ≤ lcode x ∧ lcode x ≤ lcode (T u) ∧ (content u = 0 → x.2 = false)

/-- `p(T) = ∑_u ∑_{x ∈ I_T(u), x < T(u)} w(u, x)`. -/
noncomputable def pq (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (T : Filling la.len ℓ μf) : ℤ :=
  ∑ u, ∑ x ∈ (ISet T u).filter (fun x => lcode x < lcode (T u)), wq la u x

/-! ### Helpers for the exponents and the collapse to `SOOT` -/

theorem untopD_min_ge_q {s : Finset ℕ} {d B : ℕ} (hs : ∀ y ∈ s, B ≤ y) (hd : B ≤ d) :
    B ≤ (s.min).untopD d := by
  cases h : s.min with
  | top => simpa using hd
  | coe a => exact hs a (Finset.mem_of_min h)

theorem code_le_unpr_q {k k' : ℕ} {p : Bool} (h : code (k + 1) p ≤ code (k' + 1) false) :
    k ≤ k' := by
  cases p <;> simp [code] at h <;> omega

theorem lcode_eq_cd_q (T : Filling n ℓ μf) (u : Cell ℓ μf) : lcode (T u) = T.cd u := rfl

/-- Lower bound for letters of `I_T(u)` from the left neighbour. -/
theorem iset_ge_left_q (T : Filling n ℓ μf) (hT : IsMSTP T) (i : Fin ℓ) (c : ℕ) (hc : c + 1 < μf i)
    (x : Fin n × Bool) (hx : x ∈ ISet T ⟨i, ⟨c + 1, hc⟩⟩) :
    T.cd ⟨i, ⟨c, by omega⟩⟩ ≤ lcode x := by
  classical
  unfold ISet at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  refine le_trans ?_ hx.1
  apply untopD_min_ge_q
  · intro y hy
    simp only [mem_image, mem_filter, mem_univ, true_and] at hy
    obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hy
    have := hz.row_mono i c hc
    have e1 : Filling.cd (Function.update T ⟨i, ⟨c + 1, hc⟩⟩ z) ⟨i, ⟨c, by omega⟩⟩ = T.cd ⟨i, ⟨c, by omega⟩⟩ := by
      simp only [Filling.cd, Filling.absv, Filling.pr]
      rw [Function.update_of_ne]
      intro h; simp [Sigma.mk.injEq] at h
    have e2 : Filling.cd (Function.update T ⟨i, ⟨c + 1, hc⟩⟩ z) ⟨i, ⟨c + 1, hc⟩⟩ = lcode z := by
      simp [Filling.cd, Filling.absv, Filling.pr, lcode]
    rw [e1, e2] at this; exact this
  · exact hT.row_mono i c hc

theorem soot_exponents_nonneg_q (la μ : SP) (h : μ.Subset la)
    (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hT : T ∈ SP.SOOTL la μ.parts) :
    0 ≤ pq la T ∧ ∀ u, 1 ≤ wq la u (T u) ∧
      ∀ x ∈ ISet T u, lcode x < lcode (T u) → 0 ≤ wq la u x := by
  classical
  simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and] at hT
  obtain ⟨hM, hS⟩ := hT
  have hpos : ∀ k : Fin la.len, 1 ≤ la.toStrictPart.lam (la.len - k.val) := fun k =>
    la.toStrictPart.pos _ (by omega) (by omega)
  have key : ∀ u, 1 ≤ wq la u (T u) ∧ ∀ x ∈ ISet T u, lcode x < lcode (T u) → 0 ≤ wq la u x := by
    intro u
    refine ⟨?_, ?_⟩
    · unfold wq Lof
      cases hp : (T u).2 with
      | true =>
        have := hpos (T u).1
        rw [if_pos rfl]; simp only [content]; omega
      | false =>
        have := hS u hp
        simp only [Filling.r] at this
        rw [if_neg (by simp)]; exact this
    · intro x hx _
      unfold wq Lof
      have hx1 := hpos x.1
      cases hxp : x.2 with
      | true => rw [if_pos rfl]; simp only [content]; omega
      | false =>
        rw [if_neg (by simp)]
        obtain ⟨i, ⟨c, hc⟩⟩ := u
        cases c with
        | zero => simp [content]
        | succ c =>
          have hc' : c + 1 < μ.parts.get i := hc
          have hge := iset_ge_left_q T hM i c hc' x hx
          -- flag at the left neighbour
          have hflag := flag_remark la.toStrictPart (rowOf T hM i) (fun t ht hu => by
              rw [rowOf_primed T hM i t ht] at hu
              rw [gval_rowOf la.toStrictPart T hM i t ht]
              exact hS ⟨i, ⟨t, ht⟩⟩ hu) c (by omega)
          rw [gval_rowOf la.toStrictPart T hM i c (by omega)] at hflag
          simp only [Filling.r] at hflag
          set k' := (T ⟨i, ⟨c, by omega⟩⟩).1.val
          have hk'n := (T ⟨i, ⟨c, by omega⟩⟩).1.isLt
          have hxn := x.1.isLt
          have hkx : k' ≤ x.1.val := by
            simp only [Filling.cd, Filling.absv, Filling.pr, lcode, hxp] at hge
            exact code_le_unpr_q hge
          have hmono : la.toStrictPart.lam (la.len - k') ≤ la.toStrictPart.lam (la.len - x.1.val) := by
            rcases Nat.eq_or_lt_of_le hkx with he | hlt
            · rw [he]
            · exact (la.toStrictPart.strict _ _ (by omega) (by omega) (by omega)).le
          simp only [content]
          push_cast at hflag ⊢
          omega
  refine ⟨?_, key⟩
  unfold pq
  apply sum_nonneg; intro u _
  apply sum_nonneg; intro x hx
  simp only [mem_filter] at hx
  exact (key u).2 x hx.1 hx.2

theorem exists_wq_zero_q (la μ : SP)
    (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hT : IsMSTP T)
    (hnot : T ∉ SP.SOOTL la μ.parts) : ∃ u, wq la u (T u) = 0 := by
  classical
  simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and, not_and] at hnot
  have h0 := prod_factor_eq_zero la.toStrictPart T hT (hnot hT)
  obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp h0
  have hpos := la.toStrictPart.pos (T.r u) (by simp only [Filling.r]; omega)
    (by simp only [Filling.r]; omega)
  refine ⟨u, ?_⟩
  unfold factor at hu
  unfold wq Lof
  simp only [Filling.pr, Filling.r] at hu hpos
  cases hp : (T u).2
  · simp only [hp, Bool.false_eq_true, if_false] at hu ⊢
    have h2 : (((la.toStrictPart.lam (la.len - (T u).1.val) : ℤ) - content u : ℤ) : ℚ) = 0 := by
      push_cast; exact hu
    exact_mod_cast h2
  · simp only [hp, if_true] at hu
    exfalso
    have : (1 : ℚ) ≤ la.toStrictPart.lam (la.len - (T u).1.val) := by exact_mod_cast hpos
    have : (0 : ℚ) ≤ (content u : ℚ) := by positivity
    linarith

/-- The terms outside `SOOT` vanish, for any `E : ℤ → R` with `E 0 = 1`. -/
theorem collapse_gen_q {R : Type*} [CommRing R] (E : ℤ → R) (hE : E 0 = 1) (la μ : SP) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, E (pq la T) * ∏ u, (1 - E (wq la u (T u))) =
      ∑ T ∈ SP.SOOTL la μ.parts, E (pq la T) * ∏ u, (1 - E (wq la u (T u))) := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro T hT hnot
  simp only [SP.MSTPL, MSTP, mem_filter, mem_univ, true_and] at hT
  obtain ⟨u, hu⟩ := exists_wq_zero_q la μ T hT hnot
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [hu, hE, sub_self]

/-- Exponents are nonnegative on `SOOT` (the argument after Theorem (thm:q)). -/
theorem soot_exponents_nonneg (la μ : SP) (h : μ.Subset la)
    (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hT : T ∈ SP.SOOTL la μ.parts) :
    0 ≤ pq la T ∧ ∀ u, 1 ≤ wq la u (T u) ∧
      ∀ x ∈ ISet T u, lcode x < lcode (T u) → 0 ≤ wq la u x :=
  soot_exponents_nonneg_q la μ h T hT

/-! ## Theorem (thm:q) -/

/-- The right side of Theorem (thm:q) over `SOOT`, as a power series. -/
noncomputable def qRHS (la μ : SP) : PowerSeries ℚ :=
  ∑ T ∈ SP.SOOTL la μ.parts, X ^ (pq la T).toNat * ∏ u, (1 - X ^ (wq la u (T u)).toNat)

/-- **Theorem (thm:q)**, second equality: over `MST_P` the terms outside `SOOT` vanish
  (Laurent polynomials, since exponents may be negative outside `SOOT`). -/
theorem thm_q_collapse (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts,
        LaurentPolynomial.T (pq la T) * ∏ u, (1 - LaurentPolynomial.T (wq la u (T u))) =
      (∑ T ∈ SP.SOOTL la μ.parts,
        LaurentPolynomial.T (pq la T) * ∏ u, (1 - LaurentPolynomial.T (wq la u (T u))) :
          LaurentPolynomial ℚ) :=
  collapse_gen_q LaurentPolynomial.T (by simp) la μ

/-! ## Lemma (collapse) -/

/-- Set-valued `P`-tableaux `𝒯''(μ)`. -/
def IsSetValued (S : Cell ℓ μf → Finset (Fin n × Bool)) : Prop :=
  (∀ u, (S u).Nonempty) ∧
  (∀ (i : Fin ℓ) (t : ℕ) (h : t + 1 < μf i), ∀ x ∈ S ⟨i, ⟨t, by omega⟩⟩, ∀ y ∈ S ⟨i, ⟨t + 1, h⟩⟩,
    lcode x ≤ lcode y) ∧
  (∀ (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μf i) (ht' : t' < μf i'),
    i.val + 1 = i'.val → i.val + t = i'.val + t' →
    ∀ x ∈ S ⟨i, ⟨t, ht⟩⟩, ∀ y ∈ S ⟨i', ⟨t', ht'⟩⟩, lcode x ≤ lcode y) ∧
  (∀ (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μf i) (ht' : t' < μf i'), i < i' →
    i.val + t = i'.val + t' → ∀ x, x.2 = false → ¬ (x ∈ S ⟨i, ⟨t, ht⟩⟩ ∧ x ∈ S ⟨i', ⟨t', ht'⟩⟩)) ∧
  (∀ (i : Fin ℓ) (t t' : ℕ) (ht : t < μf i) (ht' : t' < μf i), t < t' →
    ∀ x, x.2 = true → ¬ (x ∈ S ⟨i, ⟨t, ht⟩⟩ ∧ x ∈ S ⟨i, ⟨t', ht'⟩⟩)) ∧
  (∀ u, content u = 0 → ∀ x ∈ S u, x.2 = false)

/-! ### Lemma (collapse) on shifted shapes -/


theorem lcode_inj_q : Function.Injective (lcode (n := n)) := by
  intro x y h
  obtain ⟨⟨a, ha⟩, p⟩ := x
  obtain ⟨⟨b, hb⟩, q⟩ := y
  simp only [lcode, code] at h
  cases p <;> cases q <;> simp at h <;>
    first
    | omega
    | (have hab : a = b := by omega
       subst hab; rfl)

theorem untopD_min_le_q {s : Finset ℕ} {d a : ℕ} (ha : a ∈ s) : (s.min).untopD d ≤ a := by
  cases h : s.min with
  | top => exact absurd (Finset.min_eq_top.mp h) (Finset.ne_empty_of_mem ha)
  | coe b =>
    have := Finset.min_le ha
    rw [h] at this
    exact WithTop.coe_le_coe.mp this

theorem untopD_min_mem_q {s : Finset ℕ} {d : ℕ} (hs : s.Nonempty) : (s.min).untopD d ∈ s := by
  cases h : s.min with
  | top => exact absurd (Finset.min_eq_top.mp h) hs.ne_empty
  | coe b => exact Finset.mem_of_min h

theorem row_chain_q (T : Filling n ℓ μf) (hT : IsMSTP T) (i : Fin ℓ) :
    ∀ (t' : ℕ) (ht' : t' < μf i) (t : ℕ) (h : t ≤ t'),
      lcode (T ⟨i, ⟨t, lt_of_le_of_lt h ht'⟩⟩) ≤ lcode (T ⟨i, ⟨t', ht'⟩⟩) := by
  intro t'
  induction t' with
  | zero => intro ht' t h; obtain rfl : t = 0 := by omega
            exact le_rfl
  | succ t' ih =>
    intro ht' t h
    by_cases he : t = t' + 1
    · subst he; exact le_rfl
    · exact (ih (by omega) t (by omega)).trans (hT.row_mono i t' ht')

theorem col_chain_q (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (T : Filling n ℓ μf) (hT : IsMSTP T) :
    ∀ (d : ℕ) (i i' : Fin ℓ) (t t' : ℕ) (ht : t < μf i) (ht' : t' < μf i'),
      i.val + d = i'.val → i.val + t = i'.val + t' →
      lcode (T ⟨i, ⟨t, ht⟩⟩) ≤ lcode (T ⟨i', ⟨t', ht'⟩⟩) := by
  intro d
  induction d with
  | zero =>
    intro i i' t t' ht ht' h1 h2
    obtain rfl : i = i' := Fin.ext (by omega)
    obtain rfl : t = t' := by omega
    exact le_rfl
  | succ d ih =>
    intro i i' t t' ht ht' h1 h2
    have hj : i'.val - 1 < ℓ := by have := i'.isLt; omega
    have hjj : (⟨i'.val - 1, hj⟩ : Fin ℓ).val + 1 = i'.val := by simp only; omega
    have hc := hsh ⟨i'.val - 1, hj⟩ i' hjj
    exact (ih i ⟨i'.val - 1, hj⟩ t (t' + 1) ht (by omega) (by simp only; omega)
      (by simp only; omega)).trans
      (hT.col_mono ⟨i'.val - 1, hj⟩ i' (t' + 1) t' (by omega) ht' hjj (by simp only; omega))

/-- Condition from the left neighbour. -/
def PLq (T : Filling n ℓ μf) (u : Cell ℓ μf) (x : Fin n × Bool) : Prop :=
  ∀ (c : ℕ) (hc : c < μf u.1), c + 1 = u.2.val →
    lcode (T ⟨u.1, ⟨c, hc⟩⟩) ≤ lcode x ∧ ((T ⟨u.1, ⟨c, hc⟩⟩).2 = true → T ⟨u.1, ⟨c, hc⟩⟩ ≠ x)

/-- Condition from the upper neighbour. -/
def PUq (T : Filling n ℓ μf) (u : Cell ℓ μf) (x : Fin n × Bool) : Prop :=
  ∀ (i' : Fin ℓ) (c : ℕ) (hc : c < μf i'), i'.val + 1 = u.1.val → c = u.2.val + 1 →
    lcode (T ⟨i', ⟨c, hc⟩⟩) ≤ lcode x ∧ ((T ⟨i', ⟨c, hc⟩⟩).2 = false → T ⟨i', ⟨c, hc⟩⟩ ≠ x)

theorem PLq_mono {T : Filling n ℓ μf} {u : Cell ℓ μf} {x y : Fin n × Bool}
    (h : PLq T u y) (hxy : lcode y ≤ lcode x) : PLq T u x := by
  intro c hc hcu
  obtain ⟨h1, h2⟩ := h c hc hcu
  refine ⟨h1.trans hxy, fun hp hTx => h2 hp ?_⟩
  apply lcode_inj_q
  rw [hTx] at h1 ⊢
  exact le_antisymm h1 hxy

theorem PUq_mono {T : Filling n ℓ μf} {u : Cell ℓ μf} {x y : Fin n × Bool}
    (h : PUq T u y) (hxy : lcode y ≤ lcode x) : PUq T u x := by
  intro i' c hc hi hcu
  obtain ⟨h1, h2⟩ := h i' c hc hi hcu
  refine ⟨h1.trans hxy, fun hp hTx => h2 hp ?_⟩
  apply lcode_inj_q
  rw [hTx] at h1 ⊢
  exact le_antisymm h1 hxy

theorem update_mstp_iff_q (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (T : Filling n ℓ μf) (hT : IsMSTP T) (u : Cell ℓ μf) (x : Fin n × Bool)
    (hx : lcode x ≤ lcode (T u)) :
    IsMSTP (Function.update T u x) ↔ PLq T u x ∧ PUq T u x ∧ (u.2.val = 0 → x.2 = false) := by
  have he : Function.update T u x u = x := Function.update_self _ _ _
  have hn : ∀ v, v ≠ u → Function.update T u x v = T v := fun v hv => Function.update_of_ne hv _ _
  have hle : ∀ v, lcode (Function.update T u x v) ≤ lcode (T v) := by
    intro v
    by_cases hv : v = u
    · rw [hv, he]; exact hx
    · rw [hn v hv]
  have fst_eq : ∀ {v w : Cell ℓ μf}, v = w → v.1 = w.1 := fun h => congrArg Sigma.fst h
  have snd_eq : ∀ {v w : Cell ℓ μf}, v = w → v.2.val = w.2.val := fun h => by rw [h]
  have hueta : (⟨u.1, ⟨u.2.val, u.2.isLt⟩⟩ : Cell ℓ μf) = u := rfl
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · intro c hc hcu
      have hlt : c + 1 < μf u.1 := by have := u.2.isLt; omega
      have hu : (⟨u.1, ⟨c + 1, hlt⟩⟩ : Cell ℓ μf) = u := by
        obtain ⟨i, ⟨t, ht⟩⟩ := u
        simp only at hcu; subst hcu; rfl
      have hv : (⟨u.1, ⟨c, hc⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
        have := snd_eq h; simp only at this; omega
      have r' : lcode (Function.update T u x ⟨u.1, ⟨c, hc⟩⟩) ≤
          lcode (Function.update T u x ⟨u.1, ⟨c + 1, hlt⟩⟩) := hM.row_mono u.1 c hlt
      rw [hu, he, hn _ hv] at r'
      refine ⟨r', fun hp hTx => ?_⟩
      refine hM.primed_row u.1 c (c + 1) hc hlt (by omega) ?_ ?_ ?_
      · show (Function.update T u x ⟨u.1, ⟨c, hc⟩⟩).2 = true
        rw [hn _ hv]; exact hp
      · show (Function.update T u x ⟨u.1, ⟨c + 1, hlt⟩⟩).2 = true
        rw [hu, he, ← hTx]; exact hp
      · show (Function.update T u x ⟨u.1, ⟨c, hc⟩⟩).1.val + 1 =
          (Function.update T u x ⟨u.1, ⟨c + 1, hlt⟩⟩).1.val + 1
        rw [hu, he, hn _ hv, hTx]
    · intro i' c hc hi' hct
      have hv : (⟨i', ⟨c, hc⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
        have := congrArg (fun w : Cell ℓ μf => w.1.val) h; simp only at this; omega
      have r : lcode (Function.update T u x ⟨i', ⟨c, hc⟩⟩) ≤
          lcode (Function.update T u x ⟨u.1, ⟨u.2.val, u.2.isLt⟩⟩) :=
        hM.col_mono i' u.1 c u.2.val hc u.2.isLt hi' (by omega)
      rw [hueta, he, hn _ hv] at r
      refine ⟨r, fun hp hTx => ?_⟩
      refine hM.unprimed_col i' u.1 c u.2.val hc u.2.isLt (Fin.lt_def.mpr (by omega)) (by omega)
        ?_ ?_ ?_
      · show (Function.update T u x ⟨i', ⟨c, hc⟩⟩).2 = false
        rw [hn _ hv]; exact hp
      · show (Function.update T u x u).2 = false
        rw [he, ← hTx]; exact hp
      · show (Function.update T u x ⟨i', ⟨c, hc⟩⟩).1.val + 1 = (Function.update T u x u).1.val + 1
        rw [he, hn _ hv, hTx]
    · intro h0
      have hlt : 0 < μf u.1 := by have := u.2.isLt; omega
      have hu : (⟨u.1, ⟨0, hlt⟩⟩ : Cell ℓ μf) = u := by
        obtain ⟨i, ⟨t, ht⟩⟩ := u
        simp only at h0; subst h0; rfl
      have h2 : (Function.update T u x ⟨u.1, ⟨0, hlt⟩⟩).2 = false := hM.diag u.1 hlt
      rw [hu, he] at h2; exact h2
  · rintro ⟨hPL, hPU, hPD⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j s hs
      show lcode (Function.update T u x ⟨j, ⟨s, by omega⟩⟩) ≤
        lcode (Function.update T u x ⟨j, ⟨s + 1, hs⟩⟩)
      by_cases hb : (⟨j, ⟨s + 1, hs⟩⟩ : Cell ℓ μf) = u
      · have hj : u.1 = j := (fst_eq hb).symm
        subst hj
        have hst : s + 1 = u.2.val := by have := snd_eq hb; simpa using this
        have hv : (⟨u.1, ⟨s, by omega⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
          have := snd_eq h; simp only at this; omega
        rw [hb, he, hn _ hv]
        exact (hPL s (by omega) hst).1
      · rw [hn _ hb]; exact (hle _).trans (hT.row_mono j s hs)
    · intro j j' s s' hs hs' hjj hss
      show lcode (Function.update T u x ⟨j, ⟨s, hs⟩⟩) ≤
        lcode (Function.update T u x ⟨j', ⟨s', hs'⟩⟩)
      by_cases hb : (⟨j', ⟨s', hs'⟩⟩ : Cell ℓ μf) = u
      · have hj : u.1 = j' := (fst_eq hb).symm
        subst hj
        have hst : s' = u.2.val := by have := snd_eq hb; simpa using this
        have hv : (⟨j, ⟨s, hs⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
          have := congrArg (fun w : Cell ℓ μf => w.1.val) h; simp only at this; omega
        rw [hb, he, hn _ hv]
        exact (hPU j s hs hjj (by omega)).1
      · rw [hn _ hb]; exact (hle _).trans (hT.col_mono j j' s s' hs hs' hjj hss)
    · intro j s s' hs hs' hss hp hp' habs
      have hp1 : (Function.update T u x ⟨j, ⟨s, hs⟩⟩).2 = true := hp
      have hp2 : (Function.update T u x ⟨j, ⟨s', hs'⟩⟩).2 = true := hp'
      have habs' : (Function.update T u x ⟨j, ⟨s, hs⟩⟩).1.val + 1 =
          (Function.update T u x ⟨j, ⟨s', hs'⟩⟩).1.val + 1 := habs
      have hlet : Function.update T u x ⟨j, ⟨s, hs⟩⟩ = Function.update T u x ⟨j, ⟨s', hs'⟩⟩ :=
        Prod.ext (Fin.ext (by omega)) (hp1.trans hp2.symm)
      by_cases hb : (⟨j, ⟨s', hs'⟩⟩ : Cell ℓ μf) = u
      · have hj : u.1 = j := (fst_eq hb).symm
        subst hj
        have hst : s' = u.2.val := by have := snd_eq hb; simpa using this
        have hva : (⟨u.1, ⟨s, hs⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
          have := snd_eq h; simp only at this; omega
        rw [hb, he, hn _ hva] at hlet
        rw [hb, he] at hp2
        have hc : s' - 1 < μf u.1 := by omega
        have hPLc := hPL (s' - 1) hc (by omega)
        have ch := row_chain_q T hT u.1 (s' - 1) hc s (by omega)
        have hcd : lcode (T ⟨u.1, ⟨s' - 1, hc⟩⟩) = lcode x :=
          le_antisymm hPLc.1 (by rw [← hlet]; exact ch)
        have hTc := lcode_inj_q hcd
        exact hPLc.2 (by rw [hTc]; exact hp2) hTc
      · by_cases ha : (⟨j, ⟨s, hs⟩⟩ : Cell ℓ μf) = u
        · have hj : u.1 = j := (fst_eq ha).symm
          subst hj
          have hst : s = u.2.val := by have := snd_eq ha; simpa using this
          rw [ha, he, hn _ hb] at hlet
          rw [ha, he] at hp1
          have ch := row_chain_q T hT u.1 s' hs' u.2.val (by omega)
          have hcd : lcode (T u) = lcode x := le_antisymm (by rw [hlet]; exact ch) hx
          have hTu := lcode_inj_q hcd
          exact hT.primed_row u.1 u.2.val s' u.2.isLt hs' (by omega)
            (by show (T u).2 = true; rw [hTu]; exact hp1)
            (by show (T ⟨u.1, ⟨s', hs'⟩⟩).2 = true; rw [← hlet]; exact hp1)
            (by show (T u).1.val + 1 = (T ⟨u.1, ⟨s', hs'⟩⟩).1.val + 1; rw [hTu, hlet])
        · rw [hn _ ha, hn _ hb] at hlet
          rw [hn _ ha] at hp1
          rw [hn _ hb] at hp2
          exact hT.primed_row j s s' hs hs' hss hp1 hp2
            (by show (T ⟨j, ⟨s, hs⟩⟩).1.val + 1 = (T ⟨j, ⟨s', hs'⟩⟩).1.val + 1; rw [hlet])
    · intro j j' s s' hs hs' hjj hss hp hp' habs
      have hp1 : (Function.update T u x ⟨j, ⟨s, hs⟩⟩).2 = false := hp
      have hp2 : (Function.update T u x ⟨j', ⟨s', hs'⟩⟩).2 = false := hp'
      have habs' : (Function.update T u x ⟨j, ⟨s, hs⟩⟩).1.val + 1 =
          (Function.update T u x ⟨j', ⟨s', hs'⟩⟩).1.val + 1 := habs
      have hlet : Function.update T u x ⟨j, ⟨s, hs⟩⟩ = Function.update T u x ⟨j', ⟨s', hs'⟩⟩ :=
        Prod.ext (Fin.ext (by omega)) (hp1.trans hp2.symm)
      have hjlt := Fin.lt_def.mp hjj
      by_cases hb : (⟨j', ⟨s', hs'⟩⟩ : Cell ℓ μf) = u
      · have hj : u.1 = j' := (fst_eq hb).symm
        subst hj
        have hst : s' = u.2.val := by have := snd_eq hb; simpa using this
        have hva : (⟨j, ⟨s, hs⟩⟩ : Cell ℓ μf) ≠ u := fun h => by
          have := congrArg (fun w : Cell ℓ μf => w.1.val) h; simp only at this; omega
        rw [hb, he, hn _ hva] at hlet
        rw [hb, he] at hp2
        have hi'l : u.1.val - 1 < ℓ := by have := u.1.isLt; omega
        have hi' : (⟨u.1.val - 1, hi'l⟩ : Fin ℓ).val + 1 = u.1.val := by simp only; omega
        have hc' : u.2.val + 1 < μf ⟨u.1.val - 1, hi'l⟩ := by
          have := hsh ⟨u.1.val - 1, hi'l⟩ u.1 hi'; have := u.2.isLt; omega
        have hPUc := hPU ⟨u.1.val - 1, hi'l⟩ (u.2.val + 1) hc' hi' rfl
        have ch := col_chain_q hsh T hT (u.1.val - 1 - j.val) j ⟨u.1.val - 1, hi'l⟩ s (u.2.val + 1)
          hs hc' (by simp only; omega) (by simp only; omega)
        have hcd : lcode (T ⟨⟨u.1.val - 1, hi'l⟩, ⟨u.2.val + 1, hc'⟩⟩) = lcode x :=
          le_antisymm hPUc.1 (by rw [← hlet]; exact ch)
        have hTc := lcode_inj_q hcd
        exact hPUc.2 (by rw [hTc]; exact hp2) hTc
      · by_cases ha : (⟨j, ⟨s, hs⟩⟩ : Cell ℓ μf) = u
        · have hj : u.1 = j := (fst_eq ha).symm
          subst hj
          have hst : s = u.2.val := by have := snd_eq ha; simpa using this
          rw [ha, he, hn _ hb] at hlet
          rw [ha, he] at hp1
          have ch := col_chain_q hsh T hT (j'.val - u.1.val) u.1 j' u.2.val s' u.2.isLt hs'
            (by omega) (by omega)
          have hcd : lcode (T u) = lcode x := le_antisymm (by rw [hlet]; exact ch) hx
          have hTu := lcode_inj_q hcd
          exact hT.unprimed_col u.1 j' u.2.val s' u.2.isLt hs' hjj (by omega)
            (by show (T u).2 = false; rw [hTu]; exact hp1)
            (by show (T ⟨j', ⟨s', hs'⟩⟩).2 = false; rw [← hlet]; exact hp1)
            (by show (T u).1.val + 1 = (T ⟨j', ⟨s', hs'⟩⟩).1.val + 1; rw [hTu, hlet])
        · rw [hn _ ha, hn _ hb] at hlet
          rw [hn _ ha] at hp1
          rw [hn _ hb] at hp2
          exact hT.unprimed_col j j' s s' hs hs' hjj hss hp1 hp2
            (by show (T ⟨j, ⟨s, hs⟩⟩).1.val + 1 = (T ⟨j', ⟨s', hs'⟩⟩).1.val + 1; rw [hlet])
    · intro j h0
      show (Function.update T u x ⟨j, ⟨0, h0⟩⟩).2 = false
      by_cases hb : (⟨j, ⟨0, h0⟩⟩ : Cell ℓ μf) = u
      · rw [hb, he]; exact hPD (by have := snd_eq hb; simpa using this.symm)
      · rw [hn _ hb]; exact hT.diag j h0

/-- The set `I_T(u)` in terms of the two neighbours. -/
theorem mem_ISet_iff_q (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (T : Filling n ℓ μf) (hT : IsMSTP T) (u : Cell ℓ μf) (x : Fin n × Bool) :
    x ∈ ISet T u ↔
      lcode x ≤ lcode (T u) ∧ PLq T u x ∧ PUq T u x ∧ (u.2.val = 0 → x.2 = false) := by
  classical
  unfold ISet
  simp only [mem_filter, mem_univ, true_and]
  have hTu : lcode (T u) ∈ (univ.filter fun y => lcode y ≤ lcode (T u) ∧
      IsMSTP (Function.update T u y)).image lcode :=
    mem_image.mpr ⟨T u, mem_filter.mpr ⟨mem_univ _, le_rfl, by
      rw [Function.update_eq_self]; exact hT⟩, rfl⟩
  constructor
  · rintro ⟨hm, hle, hd⟩
    have hmem := untopD_min_mem_q (d := lcode (T u)) ⟨_, hTu⟩
    obtain ⟨y, hy, hym⟩ := mem_image.mp hmem
    rw [mem_filter] at hy
    obtain ⟨hPL, hPU, _⟩ := (update_mstp_iff_q hsh T hT u y hy.2.1).mp hy.2.2
    rw [← hym] at hm
    exact ⟨hle, PLq_mono hPL hm, PUq_mono hPU hm, hd⟩
  · rintro ⟨hle, hPL, hPU, hd⟩
    refine ⟨?_, hle, hd⟩
    apply untopD_min_le_q
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hle,
      (update_mstp_iff_q hsh T hT u x hle).mpr ⟨hPL, hPU, hd⟩⟩, rfl⟩

/-- Lemma (collapse), first statement, on a shifted shape. -/
theorem fiber_iff_q (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (T : Filling n ℓ μf) (hT : IsMSTP T) (S : Cell ℓ μf → Finset (Fin n × Bool)) :
    (IsSetValued S ∧ ∀ u, T u ∈ S u ∧ ∀ x ∈ S u, lcode x ≤ lcode (T u)) ↔
      ∀ u, T u ∈ S u ∧ S u ⊆ ISet T u := by
  constructor
  · rintro ⟨⟨_, h2, h3, h4, h5, h6⟩, hmax⟩ u
    refine ⟨(hmax u).1, fun x hx => (mem_ISet_iff_q hsh T hT u x).mpr
      ⟨(hmax u).2 x hx, ?_, ?_, fun h0 => h6 u h0 x hx⟩⟩
    · intro c hc hcu
      have hlt : c + 1 < μf u.1 := by have := u.2.isLt; omega
      have hu : (⟨u.1, ⟨c + 1, hlt⟩⟩ : Cell ℓ μf) = u := by
        obtain ⟨i, ⟨t, ht⟩⟩ := u
        simp only at hcu; subst hcu; rfl
      have hx' : x ∈ S ⟨u.1, ⟨c + 1, hlt⟩⟩ := by rw [hu]; exact hx
      refine ⟨h2 u.1 c hlt _ (hmax _).1 x hx', fun hp hTx => ?_⟩
      exact h5 u.1 c (c + 1) hc hlt (by omega) x (by rw [← hTx]; exact hp)
        ⟨by rw [← hTx]; exact (hmax _).1, hx'⟩
    · intro i' c hc hi' hct
      have hx' : x ∈ S ⟨u.1, ⟨u.2.val, u.2.isLt⟩⟩ := hx
      refine ⟨h3 i' u.1 c u.2.val hc u.2.isLt hi' (by omega) _ (hmax _).1 x hx', fun hp hTx => ?_⟩
      exact h4 i' u.1 c u.2.val hc u.2.isLt (Fin.lt_def.mpr (by omega)) (by omega) x
        (by rw [← hTx]; exact hp) ⟨by rw [← hTx]; exact (hmax _).1, hx'⟩
  · intro h
    have I := fun u x (hx : x ∈ S u) => (mem_ISet_iff_q hsh T hT u x).mp ((h u).2 hx)
    refine ⟨⟨fun u => ⟨_, (h u).1⟩, ?_, ?_, ?_, ?_, fun u h0 x hx => (I u x hx).2.2.2 h0⟩,
      fun u => ⟨(h u).1, fun x hx => (I u x hx).1⟩⟩
    · intro i t ht x hx y hy
      exact (I _ x hx).1.trans ((I ⟨i, ⟨t + 1, ht⟩⟩ y hy).2.1 t (show t < μf i by omega) rfl).1
    · intro i i' t t' ht ht' hi hs x hx y hy
      exact (I _ x hx).1.trans
        ((I ⟨i', ⟨t', ht'⟩⟩ y hy).2.2.1 i t ht hi (by show t = t' + 1; omega)).1
    · intro i i' t t' ht ht' hii hs x hxu hx
      have hlt := Fin.lt_def.mp hii
      have hi'l : i'.val - 1 < ℓ := by have := i'.isLt; omega
      have hi' : (⟨i'.val - 1, hi'l⟩ : Fin ℓ).val + 1 = i'.val := by simp only; omega
      have hc' : t' + 1 < μf ⟨i'.val - 1, hi'l⟩ := by
        have := hsh ⟨i'.val - 1, hi'l⟩ i' hi'; omega
      have hPUc := (I ⟨i', ⟨t', ht'⟩⟩ x hx.2).2.2.1 ⟨i'.val - 1, hi'l⟩ (t' + 1) hc' hi' rfl
      have ch := col_chain_q hsh T hT (i'.val - 1 - i.val) i ⟨i'.val - 1, hi'l⟩ t (t' + 1)
        ht hc' (by simp only; omega) (by simp only; omega)
      have hcd : lcode (T ⟨⟨i'.val - 1, hi'l⟩, ⟨t' + 1, hc'⟩⟩) = lcode x :=
        le_antisymm hPUc.1 ((I _ x hx.1).1.trans ch)
      have hTc := lcode_inj_q hcd
      exact hPUc.2 (by rw [hTc]; exact hxu) hTc
    · intro i t t' ht ht' htt x hxp hx
      have hc : t' - 1 < μf i := by omega
      have hPLc := (I ⟨i, ⟨t', ht'⟩⟩ x hx.2).2.1 (t' - 1) hc (by show t' - 1 + 1 = t'; omega)
      have ch := row_chain_q T hT i (t' - 1) hc t (by omega)
      have hcd : lcode (T ⟨i, ⟨t' - 1, hc⟩⟩) = lcode x :=
        le_antisymm hPLc.1 ((I _ x hx.1).1.trans ch)
      have hTc := lcode_inj_q hcd
      exact hPLc.2 (by rw [hTc]; exact hxp) hTc

/-- Lemma (collapse), second statement: `max S` is a `P`-tableau. -/
theorem exists_max_q (S : Cell ℓ μf → Finset (Fin n × Bool)) (hS : IsSetValued S) :
    ∃ T : Filling n ℓ μf, IsMSTP T ∧ ∀ u, T u ∈ S u ∧ ∀ x ∈ S u, lcode x ≤ lcode (T u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  choose T hTmem hTmax using fun u => Finset.exists_max_image (S u) lcode (h1 u)
  refine ⟨T, ⟨?_, ?_, ?_, ?_, ?_⟩, fun u => ⟨hTmem u, hTmax u⟩⟩
  · intro i t h; exact h2 i t h _ (hTmem _) _ (hTmem _)
  · intro i i' t t' ht ht' hi hs; exact h3 i i' t t' ht ht' hi hs _ (hTmem _) _ (hTmem _)
  · intro i t t' ht ht' htt hp hp' habs
    have habs' : (T ⟨i, ⟨t, ht⟩⟩).1.val + 1 = (T ⟨i, ⟨t', ht'⟩⟩).1.val + 1 := habs
    have hp1 : (T ⟨i, ⟨t, ht⟩⟩).2 = true := hp
    have hp2 : (T ⟨i, ⟨t', ht'⟩⟩).2 = true := hp'
    have hlet : T ⟨i, ⟨t, ht⟩⟩ = T ⟨i, ⟨t', ht'⟩⟩ :=
      Prod.ext (Fin.ext (by omega)) (hp1.trans hp2.symm)
    exact h5 i t t' ht ht' htt _ hp1 ⟨hTmem _, by rw [hlet]; exact hTmem _⟩
  · intro i i' t t' ht ht' hii hs hp hp' habs
    have habs' : (T ⟨i, ⟨t, ht⟩⟩).1.val + 1 = (T ⟨i', ⟨t', ht'⟩⟩).1.val + 1 := habs
    have hp1 : (T ⟨i, ⟨t, ht⟩⟩).2 = false := hp
    have hp2 : (T ⟨i', ⟨t', ht'⟩⟩).2 = false := hp'
    have hlet : T ⟨i, ⟨t, ht⟩⟩ = T ⟨i', ⟨t', ht'⟩⟩ :=
      Prod.ext (Fin.ext (by omega)) (hp1.trans hp2.symm)
    exact h4 i i' t t' ht ht' hii hs _ hp1 ⟨hTmem _, by rw [hlet]; exact hTmem _⟩
  · intro i h; exact h6 ⟨i, ⟨0, h⟩⟩ rfl _ (hTmem _)

theorem cell_sum_q {α R : Type*} [DecidableEq α] [CommRing R] (I : Finset α) (a : α) (ha : a ∈ I)
    (ω : α → R) :
    ∑ s ∈ I.powerset.filter (fun s => a ∈ s), (-1) ^ (s.card - 1) * ∏ x ∈ s, ω x =
      ω a * ∏ x ∈ I.erase a, (1 - ω x) := by
  have h1 : ∏ x ∈ I.erase a, (1 - ω x) = ∑ t ∈ (I.erase a).powerset, ∏ x ∈ t, (-ω x) := by
    simp only [sub_eq_add_neg]; exact Finset.prod_one_add _
  have himg : I.powerset.filter (fun s => a ∈ s) = (I.erase a).powerset.image (insert a) := by
    ext s
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hs, has⟩; exact ⟨s.erase a, erase_subset_erase a hs, insert_erase has⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨insert_subset ha (ht.trans (erase_subset _ _)), mem_insert_self _ _⟩
  have hnot : ∀ t ∈ (I.erase a).powerset, a ∉ t := fun t ht h =>
    (mem_erase.mp (mem_powerset.mp ht h)).1 rfl
  rw [h1, mul_sum, himg, sum_image]
  · refine sum_congr rfl fun t ht => ?_
    have hat := hnot t ht
    rw [card_insert_of_notMem hat, Nat.add_sub_cancel, prod_insert hat, Finset.prod_neg]; ring
  · intro t ht t' ht' h
    rw [← erase_insert (hnot t ht), ← erase_insert (hnot t' ht'), h]

open Classical in
/-- The set-valued tableaux with `max S = T`. -/
noncomputable def fibq (T : Filling n ℓ μf) : Finset (Cell ℓ μf → Finset (Fin n × Bool)) :=
  Fintype.piFinset fun u => (ISet T u).powerset.filter (fun s => T u ∈ s)

open Classical in
/-- Lemma (collapse), the identity, on a shifted shape. -/
theorem collapse_shifted_q {R : Type*} [CommRing R]
    (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (ω : Cell ℓ μf → Fin n × Bool → R) :
    ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := μf)),
        ∏ u, (-1) ^ ((S u).card - 1) * ∏ x ∈ S u, ω u x =
      ∑ T' ∈ MSTP n ℓ μf,
        ∏ u, (ω u (T' u) * ∏ x ∈ (ISet T' u).filter (fun x => lcode x < lcode (T' u)),
          (1 - ω u x)) := by
  have hmemfib : ∀ (T : Filling n ℓ μf) S, S ∈ fibq T ↔ ∀ u, T u ∈ S u ∧ S u ⊆ ISet T u := by
    intro T S
    simp only [fibq, Fintype.mem_piFinset, mem_filter, mem_powerset]
    exact forall_congr' fun u => and_comm
  have hMS : ∀ T : Filling n ℓ μf, T ∈ MSTP n ℓ μf ↔ IsMSTP T := by intro T; simp [MSTP]
  have hcover : univ.filter (IsSetValued (n := n) (μf := μf)) = (MSTP n ℓ μf).biUnion fibq := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hmemfib, hMS]
    constructor
    · intro hS
      obtain ⟨T, hT, hmax⟩ := exists_max_q S hS
      exact ⟨T, hT, (fiber_iff_q hsh T hT S).mp ⟨hS, hmax⟩⟩
    · rintro ⟨T, hT, h⟩; exact ((fiber_iff_q hsh T hT S).mpr h).1
  have hdisj : ((MSTP n ℓ μf : Finset (Filling n ℓ μf)) : Set (Filling n ℓ μf)).PairwiseDisjoint
      fibq := by
    intro T hT T' hT' hne
    show Disjoint (fibq T) (fibq T')
    rw [Finset.disjoint_left]
    intro S hS hS'
    apply hne
    have h1 := ((fiber_iff_q hsh T ((hMS T).mp hT) S).mpr ((hmemfib T S).mp hS)).2
    have h2 := ((fiber_iff_q hsh T' ((hMS T').mp hT') S).mpr ((hmemfib T' S).mp hS')).2
    funext u
    exact lcode_inj_q (le_antisymm ((h2 u).2 _ (h1 u).1) ((h1 u).2 _ (h2 u).1))
  rw [hcover, sum_biUnion hdisj]
  refine sum_congr rfl fun T hT => ?_
  have hTM := (hMS T).mp hT
  unfold fibq
  refine (Finset.prod_univ_sum (fun u => (ISet T u).powerset.filter (fun s => T u ∈ s))
    (fun u s => (-1 : R) ^ (s.card - 1) * ∏ x ∈ s, ω u x)).symm.trans ?_
  refine prod_congr rfl fun u _ => ?_
  have hTu : T u ∈ ISet T u := (mem_ISet_iff_q hsh T hTM u (T u)).mpr
    ⟨le_rfl, (update_mstp_iff_q hsh T hTM u (T u) le_rfl).mp
      (by rw [Function.update_eq_self]; exact hTM)⟩
  rw [cell_sum_q _ _ hTu]
  congr 2
  ext x
  simp only [mem_erase, mem_filter]
  constructor
  · rintro ⟨hne, hx⟩
    refine ⟨hx, lt_of_le_of_ne ((mem_ISet_iff_q hsh T hTM u x).mp hx).1 fun h => hne (lcode_inj_q h)⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hx⟩

open Classical in
/-- **Lemma (collapse).** On a shifted shape (`hsh`: each row is at least one cell shorter than
  the row above; without this the statement is false, e.g. `μf = [3, 0, 1]`, `n = 2`). -/
theorem lem_collapse {R : Type*} [CommRing R]
    (hsh : ∀ i i' : Fin ℓ, i.val + 1 = i'.val → μf i' + 1 ≤ μf i)
    (T : Filling n ℓ μf) (hT : IsMSTP T)
    (ω : Cell ℓ μf → Fin n × Bool → R) :
    (∀ S : Cell ℓ μf → Finset (Fin n × Bool),
      (IsSetValued S ∧ ∀ u, T u ∈ S u ∧ ∀ x ∈ S u, lcode x ≤ lcode (T u)) ↔
        ∀ u, T u ∈ S u ∧ S u ⊆ ISet T u) ∧
    (∀ S : Cell ℓ μf → Finset (Fin n × Bool), IsSetValued S →
      ∃ T' : Filling n ℓ μf, IsMSTP T' ∧ ∀ u, T' u ∈ S u ∧ ∀ x ∈ S u, lcode x ≤ lcode (T' u)) ∧
    ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := μf)),
        ∏ u, (-1) ^ ((S u).card - 1) * ∏ x ∈ S u, ω u x =
      ∑ T' ∈ univ.filter (IsMSTP (n := n) (μ := μf)),
        ∏ u, (ω u (T' u) * ∏ x ∈ (ISet T' u).filter (fun x => lcode x < lcode (T' u)),
          (1 - ω u x)) :=
  ⟨fiber_iff_q hsh T hT, exists_max_q, collapse_shifted_q hsh ω⟩

/-! ## `K`-theoretic factorial `GP`-functions -/

section GP
variable {K : Type*} [Field K]

/-- `x ⊕ y = x + y + β x y`. -/
def oplusK (β x y : K) : K := x + y + β * x * y
/-- `x ⊖ y = (x - y) / (1 + β y)`. -/
def ominusK (β x y : K) : K := (x - y) / (1 + β * y)
/-- `π(x, y) = (x ⊕ y) / (x ⊖ y)`. -/
def piK (β x y : K) : K := oplusK β x y / ominusK β x y
/-- `[x | b]^k = ∏_{m=1}^k (x ⊕ b_m)`. -/
def facK (β x : K) (b : ℕ → K) (k : ℕ) : K := ∏ m ∈ range k, oplusK β x (b (m + 1))

/-- `GP~_κ(x_1, …, x_n | b)`: sum over injective `a : {1..r} → {1..n}`. -/
noncomputable def GPt (β : K) (x : Fin n → K) (b : ℕ → K) (κ : List ℕ) : K :=
  ∑ a : Fin κ.length ↪ Fin n,
    (∏ i, facK β (x (a i)) b (κ.get i)) *
      (∏ i, ∏ i', if i < i' then piK β (x (a i)) (x (a i')) else 1) *
      ∏ i, ∏ j, if j ∈ Set.range a then 1 else piK β (x (a i)) (x j)

end GP

/-- Add one box to each row in `A` (0-based rows; row `ℓ` appends a new row `1`). -/
def addBoxes (μ : List ℕ) (A : Finset ℕ) : List ℕ :=
  (List.range μ.length).map (fun i => μ.getD i 0 + if i ∈ A then 1 else 0) ++
    (if μ.length ∈ A then [1] else [])

/-- `Add_n(μ)`: rows where adding a box gives a strict partition of length `≤ n`. -/
def addRows (n : ℕ) (μ : List ℕ) : Finset ℕ :=
  (range (μ.length + 1)).filter fun i =>
    (bump μ i).Pairwise (· > ·) ∧ (bump μ i).length ≤ n

/-- Variables for Lemma (Kchev): `x_1..x_n`, `b'_2, b'_3, …`, `β`. -/
abbrev KVar (n : ℕ) := Fin n ⊕ ℕ ⊕ Unit
/-- The field of rational functions in these variables. -/
abbrev KField (n : ℕ) := FractionRing (MvPolynomial (KVar n) ℚ)

noncomputable def kx (i : Fin n) : KField n := algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (KVar n) ℚ)
noncomputable def kb (k : ℕ) : KField n :=
  if k ≤ 1 then 0 else algebraMap _ _ (MvPolynomial.X (Sum.inr (Sum.inl k)) : MvPolynomial (KVar n) ℚ)
noncomputable def kβ : KField n := algebraMap _ _ (MvPolynomial.X (Sum.inr (Sum.inr ())) : MvPolynomial (KVar n) ℚ)

/-! ## The point evaluation `F(λ, ν)` -/

/-- `q` in `ℚ(q)`. -/
noncomputable def qq : RatFunc ℚ := RatFunc.X

/-- `b'_1 = 0`, `b'_{c+1} = 1 - q^{-c}`. -/
noncomputable def bq (k : ℕ) : RatFunc ℚ := if k ≤ 1 then 0 else 1 - (qq ^ (k - 1))⁻¹

/-- `x_a = 1 - q^{λ_a}`. -/
noncomputable def xq (la : SP) (a : Fin la.len) : RatFunc ℚ := 1 - qq ^ la.part a

/-- `F(λ, ν) = GP_ν(1 - q^{λ_1}, …, 1 - q^{λ_n} | b')` with `β = -1`. -/
noncomputable def Fpt (la : SP) (ν : List ℕ) : RatFunc ℚ := GPt (-1) (xq la) bq ν

/-- `(q; q)_k`. -/
noncomputable def qPoch (k : ℕ) : RatFunc ℚ := ∏ j ∈ range k, (1 - qq ^ (j + 1))

/-- `F(λ, λ) = ∏ (q;q)_{λ_i} ∏_{i<j} (1 - q^{λ_i+λ_j}) / (1 - q^{λ_i-λ_j})`. -/
noncomputable def FlamFormula (la : SP) : RatFunc ℚ :=
  (∏ i ∈ range la.len, qPoch (la.part i)) *
    ∏ i ∈ range la.len, ∏ j ∈ range la.len,
      if i < j then (1 - qq ^ (la.part i + la.part j)) / (1 - qq ^ (la.part i - la.part j)) else 1

/-- Rows carrying a minimal cell of `λ/μ`. -/
def minRows (la : SP) (μ : List ℕ) : Finset ℕ :=
  (range (μ.length + 1)).filter fun i =>
    (bump μ i).Pairwise (· > ·) ∧ μ.getD i 0 + 1 ≤ la.part i

/-! ### List facts for `addBoxes`, `minRows` and sizes -/

theorem list_sum_eq_range_q : ∀ (l : List ℕ) (N : ℕ), l.length ≤ N →
    l.sum = ∑ i ∈ range N, l.getD i 0
  | [], N, _ => by simp
  | a :: t, 0, h => by simp at h
  | a :: t, N + 1, h => by
    rw [sum_range_succ', List.sum_cons, list_sum_eq_range_q t N (by simp at h; omega)]
    simp [add_comm]

theorem size_eq_range_q (la : SP) (N : ℕ) (hN : la.len ≤ N) :
    la.size = ∑ i ∈ range N, la.part i :=
  list_sum_eq_range_q la.parts N hN

theorem part_eq_zero_q (la : SP) {i : ℕ} (hi : la.len ≤ i) : la.part i = 0 := by
  simp [SP.part, SP.len] at hi ⊢; simp [List.getD_eq_getElem?_getD, hi]

theorem part_pos_q (la : SP) {i : ℕ} (hi : i < la.len) : 0 < la.part i := by
  simp only [SP.part, List.getD_eq_getElem?_getD, SP.len] at hi ⊢
  rw [List.getElem?_eq_getElem hi]; exact la.pos _ (List.getElem_mem hi)

theorem list_ext_getD_pos_q : ∀ (l₁ l₂ : List ℕ), (∀ p ∈ l₁, 0 < p) → (∀ p ∈ l₂, 0 < p) →
    (∀ i, l₁.getD i 0 = l₂.getD i 0) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: t, _, h2, h => by have := h 0; have := h2 b (by simp); simp_all
  | a :: t, [], h1, _, h => by have := h 0; have := h1 a (by simp); simp_all
  | a :: t, b :: s, h1, h2, h => by
    have e0 := h 0
    simp only [List.getD_cons_zero] at e0
    rw [e0, list_ext_getD_pos_q t s (fun p hp => h1 p (by simp [hp]))
      (fun p hp => h2 p (by simp [hp])) (fun i => by simpa using h (i + 1))]

theorem size_le_q {μ la : SP} (h : μ.Subset la) : μ.size ≤ la.size := by
  rw [size_eq_range_q μ la.len h.1, size_eq_range_q la la.len le_rfl]
  exact sum_le_sum fun i _ => h.2 i

theorem eq_of_size_q {μ la : SP} (h : μ.Subset la) (hs : la.size ≤ μ.size) : μ.parts = la.parts := by
  rw [size_eq_range_q μ la.len h.1, size_eq_range_q la la.len le_rfl] at hs
  have heq := (sum_le_sum (fun i (_ : i ∈ range la.len) => h.2 i)).antisymm hs
  have hall := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ range la.len) => h.2 i)).mp heq
  apply list_ext_getD_pos_q _ _ μ.pos la.pos
  intro i
  by_cases hi : i < la.len
  · exact hall i (mem_range.mpr hi)
  · have := h.1
    have a := part_eq_zero_q μ (i := i) (by omega)
    have b := part_eq_zero_q la (i := i) (by omega)
    simp only [SP.part] at a b; rw [a, b]

theorem getD_addBoxes_q (μ : List ℕ) (A : Finset ℕ) (hA : A ⊆ range (μ.length + 1)) (i : ℕ) :
    (addBoxes μ A).getD i 0 = μ.getD i 0 + if i ∈ A then 1 else 0 := by
  unfold addBoxes
  rcases lt_trichotomy i μ.length with hi | hi | hi
  · rw [List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  · subst hi
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self]
    simp [List.getD_eq_getElem?_getD]
    split_ifs <;> simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have : i ∉ A := fun h => by have := hA h; simp at this; omega
    simp only [this, if_false, List.length_map, List.length_range, add_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show μ.length ≤ i by omega)]
    split_ifs
    · rw [List.getElem?_eq_none (by simp; omega)]
    · simp

theorem length_addBoxes_q (μ : List ℕ) (A : Finset ℕ) :
    (addBoxes μ A).length = μ.length + if μ.length ∈ A then 1 else 0 := by
  unfold addBoxes; split_ifs <;> simp

theorem minRows_sub_q (la : SP) (μ : List ℕ) : minRows la μ ⊆ range (μ.length + 1) :=
  filter_subset _ _

/-- What `i ∈ minRows` says, in `getD` form. -/
theorem minRows_spec_q (la : SP) (μ : List ℕ) {i : ℕ} (hi : i ∈ minRows la μ) :
    i ≤ μ.length ∧ μ.getD i 0 + 1 ≤ la.part i ∧ (0 < i → μ.getD i 0 + 1 < μ.getD (i - 1) 0) := by
  simp only [minRows, mem_filter, mem_range] at hi
  obtain ⟨hi1, hb, hl⟩ := hi
  refine ⟨by omega, hl, fun hpos => ?_⟩
  have hp := List.pairwise_iff_getElem.mp hb
  unfold bump at hp
  split_ifs at hp with hlt
  · have := hp (i - 1) i (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_set, if_neg (show i ≠ i - 1 by omega)] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show i - 1 < μ.length by omega), Option.getD_some] at this ⊢
    simpa using this
  · have hie : i = μ.length := by omega
    subst hie
    have := hp (μ.length - 1) μ.length (by simp; try omega) (by simp) (by omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_right (le_refl _)] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show μ.length - 1 < μ.length by omega),
      List.getElem?_eq_none (le_refl _), Option.getD_some, Option.getD_none]
    simpa using this

theorem gap_q (μ : SP) : ∀ d i, i + d ≤ μ.len → μ.part (i + d) + d ≤ μ.part i
  | 0, i, _ => by simp
  | d + 1, i, h => by
    have ih := gap_q μ d i (by omega)
    have hstep : μ.part (i + d + 1) + 1 ≤ μ.part (i + d) := by
      by_cases hl : i + d + 1 < μ.len
      · have := SP.getElem_lt (la := μ) (show i + d < i + d + 1 by omega) hl
        simp only [SP.part, List.getD_eq_getElem?_getD, SP.len] at hl ⊢
        rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (by omega)]
        simpa using this
      · rw [part_eq_zero_q μ (by omega)]
        have := part_pos_q μ (i := i + d) (by omega); omega
    rw [show i + (d + 1) = i + d + 1 by omega]; omega

theorem addBoxes_sp_q (la μ : SP) (h : μ.Subset la) (A : Finset ℕ) (hA : A ⊆ minRows la μ.parts)
    (hne : A.Nonempty) :
    ∃ ν : SP, ν.parts = addBoxes μ.parts A ∧ ν.Subset la ∧ μ.size < ν.size := by
  have hAr : A ⊆ range (μ.parts.length + 1) := hA.trans (minRows_sub_q la μ.parts)
  have hD := getD_addBoxes_q μ.parts A hAr
  have hlen := length_addBoxes_q μ.parts A
  have hspec := fun i (hi : i ∈ A) => minRows_spec_q la μ.parts (hA hi)
  have hgap := gap_q μ
  have hμl : μ.parts.length = μ.len := rfl
  -- strictness
  have hstrict : (addBoxes μ.parts A).Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, hD, hD]
    have hjl : j ≤ μ.len := by rw [hlen] at hj; split_ifs at hj <;> omega
    have g := hgap (j - i) i (by omega)
    rw [show i + (j - i) = j by omega] at g
    simp only [SP.part] at g
    by_cases hj2 : j = i + 1
    · subst hj2
      by_cases hjA : i + 1 ∈ A
      · have := (hspec _ hjA).2.2 (by omega)
        simp only [Nat.add_sub_cancel] at this
        split_ifs <;> omega
      · split_ifs <;> omega
    · split_ifs <;> omega
  have hpos : ∀ p ∈ addBoxes μ.parts A, 0 < p := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [← List.getD_eq_getElem _ 0, hD]
    by_cases hkA : k ∈ A
    · simp [hkA]
    · have hkl : k < μ.len := by
        rw [hlen] at hk
        by_contra hc
        split_ifs at hk with hh
        · exact hkA (by rwa [show k = μ.parts.length by simp [SP.len] at hc; omega])
        · simp [SP.len] at hc; omega
      have := part_pos_q μ hkl; simp only [SP.part] at this
      simp only [hkA, if_false, add_zero]; exact this
  refine ⟨⟨addBoxes μ.parts A, hstrict, hpos⟩, rfl, ⟨?_, ?_⟩, ?_⟩
  · show (addBoxes μ.parts A).length ≤ la.len
    rw [hlen]
    split_ifs with hh
    · have := (hspec _ hh).2.1
      have hlt : μ.parts.length < la.len := by
        by_contra hc; rw [part_eq_zero_q la (by omega)] at this; omega
      omega
    · simpa [SP.len] using h.1
  · intro i
    show (addBoxes μ.parts A).getD i 0 ≤ la.part i
    rw [hD]
    split_ifs with hh
    · exact (hspec _ hh).2.1
    · simpa [SP.part, List.getD_eq_getElem?_getD] using h.2 i
  · show μ.size < (addBoxes μ.parts A).sum
    rw [list_sum_eq_range_q _ (μ.len + 1) (by rw [hlen]; simp only [SP.len]; split_ifs <;> omega),
      size_eq_range_q μ (μ.len + 1) (by omega)]
    simp only [hD, sum_add_distrib, sum_boole]
    have : (filter (fun i => i ∈ A) (range (μ.len + 1))).card = A.card := by
      congr 1; ext i; simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by have := hAr h; simpa [SP.len] using this, h⟩⟩
    simp only [Nat.cast_id] at this ⊢
    rw [this]; simp only [SP.part]
    have := hne.card_pos; omega


/-! ### Lemma (point): the specialization `x_a = 1 - q^{λ_a}`, `β = -1` -/

theorem qq_ne_zero_q : qq ≠ 0 := RatFunc.X_ne_zero

theorem qpow_ne_one_q {k : ℕ} (hk : 0 < k) : qq ^ k ≠ 1 := by
  intro h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ k) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this; omega

theorem get_eq_part_q (ν : SP) (j : Fin ν.parts.length) : ν.parts.get j = ν.part j := by
  simp [SP.part, List.getD_eq_getElem?_getD]

theorem oplus_q (L m : ℕ) :
    oplusK (-1 : RatFunc ℚ) (1 - qq ^ L) (bq (m + 1)) = 1 - qq ^ L * (qq ^ m)⁻¹ := by
  unfold oplusK bq
  rcases m with _ | m
  · simp
  · rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; ring

theorem facK_q (L k : ℕ) :
    facK (-1 : RatFunc ℚ) (1 - qq ^ L) bq k = ∏ m ∈ range k, (1 - qq ^ L * (qq ^ m)⁻¹) := by
  unfold facK; exact prod_congr rfl fun m _ => oplus_q L m

theorem facK_zero_q (L k : ℕ) (h : L < k) : facK (-1 : RatFunc ℚ) (1 - qq ^ L) bq k = 0 := by
  rw [facK_q]
  apply prod_eq_zero (mem_range.mpr h)
  rw [mul_inv_cancel₀ (pow_ne_zero _ qq_ne_zero_q), sub_self]

theorem facK_self_q (L : ℕ) : facK (-1 : RatFunc ℚ) (1 - qq ^ L) bq L = qPoch L := by
  rw [facK_q, qPoch, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have : qq ^ L = qq ^ (L - 1 - j) * qq ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ qq_ne_zero_q), one_mul]

theorem pi_q {a b : ℕ} (h : b < a) :
    piK (-1 : RatFunc ℚ) (1 - qq ^ a) (1 - qq ^ b) = (1 - qq ^ (a + b)) / (1 - qq ^ (a - b)) := by
  have hb : qq ^ b ≠ 0 := pow_ne_zero _ qq_ne_zero_q
  have h1 : oplusK (-1 : RatFunc ℚ) (1 - qq ^ a) (1 - qq ^ b) = 1 - qq ^ (a + b) := by
    unfold oplusK; rw [pow_add]; ring
  have h2 : ominusK (-1 : RatFunc ℚ) (1 - qq ^ a) (1 - qq ^ b) = 1 - qq ^ (a - b) := by
    unfold ominusK
    have : qq ^ a = qq ^ (a - b) * qq ^ b := by rw [← pow_add]; congr 1; omega
    have hd : (1 + -1 * (1 - qq ^ b)) = qq ^ b := by ring
    rw [hd, div_eq_iff hb, this]; ring
  unfold piK; rw [h1, h2]

/-- A term of `F(λ, ν)` vanishes as soon as some `ν_i > λ_{a_i}`. -/
theorem point_term_zero_q (la : SP) (ν : List ℕ) (a : Fin ν.length ↪ Fin la.len)
    (i : Fin ν.length) (hi : la.part (a i) < ν.get i) :
    (∏ i, facK (-1 : RatFunc ℚ) (xq la (a i)) bq (ν.get i)) *
      (∏ i, ∏ i', if i < i' then piK (-1 : RatFunc ℚ) (xq la (a i)) (xq la (a i')) else 1) *
      (∏ i, ∏ j, if j ∈ Set.range a then 1 else piK (-1 : RatFunc ℚ) (xq la (a i)) (xq la j)) = 0 := by
  apply mul_eq_zero_of_left; apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ i)
  unfold xq; exact facK_zero_q _ _ hi

theorem point_i_q (la ν : SP) (hlen : ν.len ≤ la.len) (hns : ¬ ν.Subset la) :
    Fpt la ν.parts = 0 := by
  unfold Fpt GPt
  apply sum_eq_zero; intro a _
  obtain ⟨i, hi⟩ : ∃ i : Fin ν.parts.length, la.part (a i) < ν.parts.get i := by
    by_contra hcon; push_neg at hcon
    apply hns; refine ⟨hlen, fun i => ?_⟩
    by_cases hi : i < ν.len
    · by_contra hlt; push_neg at hlt
      have hmap : ∀ j : Fin ν.parts.length, j.val ≤ i → (a j).val < i := by
        intro j hj
        by_contra hge; push_neg at hge
        have h1 := hcon j
        have g1 := gap_q la ((a j).val - i) i (by have := (a j).isLt; omega)
        have g2 := gap_q ν (i - j.val) j.val (by omega)
        rw [show i + ((a j).val - i) = (a j).val by omega] at g1
        rw [show j.val + (i - j.val) = i by omega] at g2
        rw [get_eq_part_q] at h1
        omega
      have hinj : Function.Injective (fun k : Fin (i + 1) =>
          (⟨(a ⟨k.val, by have := k.isLt; simp only [SP.len] at hi; omega⟩).val,
            hmap _ (by have := k.isLt; simp only; omega)⟩ : Fin i)) := by
        intro x y hxy
        have := a.injective (Fin.ext (Fin.mk.inj hxy))
        exact Fin.ext (Fin.mk.inj this)
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    · rw [part_eq_zero_q ν (by omega)]; exact Nat.zero_le _
  exact point_term_zero_q la ν.parts a i hi

theorem point_ii_q (la : SP) : Fpt la la.parts = FlamFormula la := by
  have hlen : la.parts.length = la.len := rfl
  unfold Fpt GPt
  refine (Finset.sum_eq_single (Function.Embedding.refl _ : Fin la.parts.length ↪ Fin la.len)
    ?_ ?_).trans ?_
  rotate_left 2
  · rw [← mul_one (FlamFormula la)]
    unfold FlamFormula
    simp only [Finset.prod_range]
    congr 1
    · congr 1
      · refine prod_congr rfl fun i _ => ?_
        simp only [Function.Embedding.refl_apply, xq]
        rw [get_eq_part_q]; exact facK_self_q _
      · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
        change (if i < j then piK (-1 : RatFunc ℚ) (1 - qq ^ la.part i) (1 - qq ^ la.part j) else 1) =
          if (i : ℕ) < (j : ℕ) then
            (1 - qq ^ (la.part i + la.part j)) / (1 - qq ^ (la.part i - la.part j)) else 1
        by_cases hij : i < j
        · have g := gap_q la (j.val - i.val) i.val (by have := j.isLt; omega)
          rw [show i.val + (j.val - i.val) = j.val by omega] at g
          rw [if_pos hij, if_pos (Fin.lt_def.mp hij), pi_q (by have := Fin.lt_def.mp hij; omega)]
        · rw [if_neg hij, if_neg (fun h => hij (Fin.lt_def.mpr h))]
    · refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
      rw [if_pos ⟨j, rfl⟩]
  · intro a _ hne
    obtain ⟨i, hi⟩ : ∃ i : Fin la.parts.length, la.part (a i) < la.parts.get i := by
      by_contra hcon; push_neg at hcon
      apply hne
      have hfix : ∀ m, ∀ i : Fin la.parts.length, i.val = m → (a i).val = i.val := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro i him
          have h1 := hcon i
          rw [get_eq_part_q] at h1
          have hle : (a i).val ≤ i.val := by
            by_contra hgt; push_neg at hgt
            have g := gap_q la ((a i).val - i.val) i.val (by have := (a i).isLt; omega)
            rw [show i.val + ((a i).val - i.val) = (a i).val by omega] at g
            omega
          rcases Nat.lt_or_ge (a i).val i.val with hlt | hge
          · have h2 := ih (a i).val (by omega) ⟨(a i).val, by have := i.isLt; omega⟩ rfl
            have h3 : a ⟨(a i).val, by have := i.isLt; omega⟩ = a i := Fin.ext h2
            have h4 := congrArg Fin.val (a.injective h3)
            simp only at h4; omega
          · omega
      ext i
      simp [hfix _ i rfl]
    exact point_term_zero_q la la.parts a i hi
  · intro h; exact absurd (mem_univ _) h

theorem point_empty_q (la : SP) : Fpt la [] = 1 := by
  unfold Fpt GPt
  simp

theorem getD_bump_q (l : List ℕ) (i : ℕ) (hi : i ≤ l.length) (j : ℕ) :
    (bump l i).getD j 0 = l.getD j 0 + if j = i then 1 else 0 := by
  have := getD_addBoxes_q l {i} (by simp; omega) j
  simp only [mem_singleton] at this
  rw [← this]
  congr 1
  unfold bump addBoxes
  apply List.ext_getElem?
  intro m
  by_cases hlt : i < l.length
  · simp only [hlt, if_true, mem_singleton, show l.length ≠ i by omega, if_false, List.append_nil,
      List.getElem?_set, List.getElem?_map, List.getElem?_range]
    by_cases hm : m < l.length
    · simp only [List.getElem?_range hm, Option.map_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hlt, Option.getD_some]
      by_cases hmi : i = m
      · subst hmi; simp [hlt]
      · simp [hmi, Ne.symm hmi]
    · have hmi : i ≠ m := by omega
      simp [hmi, List.getElem?_eq_none (show l.length ≤ m by omega), hm]
  · have hie : i = l.length := by omega
    subst hie
    simp only [lt_irrefl, if_false, mem_singleton, if_true]
    by_cases hm : m < l.length
    · rw [List.getElem?_append_left hm, List.getElem?_append_left (by simpa using hm)]
      simp [List.getElem?_range hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
        show m ≠ l.length by omega]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
      simp

theorem length_bump_q (l : List ℕ) (i : ℕ) :
    (bump l i).length = l.length + if i < l.length then 0 else 1 := by
  unfold bump; split_ifs <;> simp


/-! ### Lemma (point)(iii) -/

theorem qpow_inj_q {a b : ℕ} (h : qq ^ a = qq ^ b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : qq ^ b = qq ^ a * qq ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [h] at this
    exact qpow_ne_one_q (k := b - a) (by omega)
      (mul_left_cancel₀ (pow_ne_zero b qq_ne_zero_q) (by rw [mul_one]; exact this.symm))
  · have : qq ^ a = qq ^ b * qq ^ (a - b) := by rw [← pow_add]; congr 1; omega
    rw [← h] at this
    exact qpow_ne_one_q (k := a - b) (by omega)
      (mul_left_cancel₀ (pow_ne_zero a qq_ne_zero_q) (by rw [mul_one]; exact this.symm))

theorem xq_inj_q (la : SP) : Function.Injective (xq la) := by
  intro i j hij
  unfold xq at hij
  have h1 := qpow_inj_q (sub_right_injective hij)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
  · have g := gap_q la (j.val - i.val) i.val (by have := j.isLt; omega)
    rw [show i.val + (j.val - i.val) = j.val by omega] at g; omega
  · have g := gap_q la (i.val - j.val) j.val (by have := i.isLt; omega)
    rw [show j.val + (i.val - j.val) = i.val by omega] at g; omega

theorem one_sub_bq_q (m : ℕ) : 1 + -1 * bq (m + 1) = (qq ^ m)⁻¹ := by
  unfold bq
  rcases m with _ | m
  · simp
  · rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; ring

theorem bump_spec_q (l : List ℕ) {i : ℕ} (hi : i ≤ l.length) (hb : (bump l i).Pairwise (· > ·))
    (hpos : 0 < i) : l.getD i 0 + 1 < l.getD (i - 1) 0 := by
  have hp := List.pairwise_iff_getElem.mp hb (i - 1) i
    (by rw [length_bump_q]; split_ifs <;> omega) (by rw [length_bump_q]; split_ifs <;> omega)
    (by omega)
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_bump_q _ _ hi,
    getD_bump_q _ _ hi] at hp
  simp only [show i - 1 ≠ i by omega, if_false, if_true, add_zero] at hp
  exact hp

theorem addRows_spec_q (n : ℕ) (l : List ℕ) {i : ℕ} (hi : i ∈ addRows n l) :
    i ≤ l.length ∧ (0 < i → l.getD i 0 + 1 < l.getD (i - 1) 0) ∧ (i = l.length → l.length + 1 ≤ n) := by
  simp only [addRows, mem_filter, mem_range] at hi
  obtain ⟨hi1, hb, hl⟩ := hi
  refine ⟨by omega, bump_spec_q l (by omega) hb, fun he => ?_⟩
  rw [length_bump_q] at hl
  rw [if_neg (by omega)] at hl; exact hl

theorem addBoxes_sp'_q (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) (A : Finset ℕ) (hA : A ⊆ addRows n μ.parts) :
    ∃ ν : SP, ν.parts = addBoxes μ.parts A ∧ ν.len ≤ n := by
  have hAr : A ⊆ range (μ.parts.length + 1) := hA.trans (filter_subset _ _)
  have hD := getD_addBoxes_q μ.parts A hAr
  have hlen := length_addBoxes_q μ.parts A
  have hspec := fun i (hi : i ∈ A) => addRows_spec_q n μ.parts (hA hi)
  have hgap := gap_q μ
  have hstrict : (addBoxes μ.parts A).Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, hD, hD]
    have hjl : j ≤ μ.len := by rw [hlen] at hj; simp only [SP.len]; split_ifs at hj <;> omega
    have g := hgap (j - i) i (by omega)
    rw [show i + (j - i) = j by omega] at g
    simp only [SP.part] at g
    by_cases hj2 : j = i + 1
    · subst hj2
      by_cases hjA : i + 1 ∈ A
      · have := (hspec _ hjA).2.1 (by omega)
        simp only [Nat.add_sub_cancel] at this
        split_ifs <;> omega
      · split_ifs <;> omega
    · split_ifs <;> omega
  have hpos : ∀ p ∈ addBoxes μ.parts A, 0 < p := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [← List.getD_eq_getElem _ 0, hD]
    by_cases hkA : k ∈ A
    · simp [hkA]
    · have hkl : k < μ.len := by
        rw [hlen] at hk
        by_contra hc
        split_ifs at hk with hh
        · exact hkA (by rwa [show k = μ.parts.length by simp [SP.len] at hc; omega])
        · simp [SP.len] at hc; omega
      have := part_pos_q μ hkl; simp only [SP.part] at this
      simp only [hkA, if_false, add_zero]; exact this
  refine ⟨⟨addBoxes μ.parts A, hstrict, hpos⟩, rfl, ?_⟩
  show (addBoxes μ.parts A).length ≤ n
  rw [hlen]
  split_ifs with hh
  · exact (hspec _ hh).2.2 rfl
  · simpa [SP.len] using hμ

theorem addBoxes_empty_q (l : List ℕ) : addBoxes l ∅ = l := by
  unfold addBoxes
  simp only [notMem_empty, if_false, add_zero, List.append_nil]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem minRows_sub_addRows_q (la μ : SP) (h : μ.Subset la) :
    minRows la μ.parts ⊆ addRows la.len μ.parts := by
  intro i hi
  have hs := minRows_spec_q la μ.parts hi
  simp only [minRows, mem_filter, mem_range] at hi
  simp only [addRows, mem_filter, mem_range]
  refine ⟨hi.1, hi.2.1, ?_⟩
  rw [length_bump_q]
  have h1 : μ.parts.length ≤ la.len := h.1
  split_ifs with hlt
  · omega
  · have hie : i = μ.parts.length := by omega
    have h2 := hs.2.1
    by_contra hc
    rw [part_eq_zero_q la (by omega)] at h2; omega

/-! ### Lemma (Kchev): the paper's direct proof. Identity (b) -/

section KchevB
variable {K : Type*} [Field K]

/-- A Lagrange interpolation identity (nodes `u_k` and `-1`, polynomial `∏ (1 - u_j z)` at `0`). -/
theorem lagr_q {ι : Type*} [DecidableEq ι] (U : Finset ι) (u : ι → K) (hinj : Set.InjOn u U)
    (h1 : ∀ k ∈ U, u k ≠ -1) :
    ∑ k ∈ U, (1 - u k) * ∏ j ∈ U.erase k, (u j * (1 - u k * u j) / (u j - u k)) =
      1 - ∏ j ∈ U, u j := by
  classical
  set v : Option ι → K := fun o => o.elim (-1) u with hv
  have hvs : Set.InjOn v (insertNone U : Finset (Option ι)) := by
    intro o1 h1' o2 h2' h
    rcases o1 with _ | a <;> rcases o2 with _ | c
    · rfl
    · exact absurd h.symm (h1 c (by simpa using h2'))
    · exact absurd h (h1 a (by simpa using h1'))
    · exact congrArg some (hinj (by simpa using h1') (by simpa using h2') h)
  set P : Polynomial K := ∏ j ∈ U, (1 - Polynomial.C (u j) * Polynomial.X) with hP
  have hdeg : P.degree < ((insertNone U).card : WithBot ℕ) := by
    have hnat : P.natDegree ≤ U.card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      rw [card_eq_sum_ones]
      refine sum_le_sum fun j _ => ?_
      have : (1 - Polynomial.C (u j) * Polynomial.X : Polynomial K) =
          Polynomial.C (-u j) * Polynomial.X + Polynomial.C 1 := by
        simp only [map_neg, map_one]; ring
      rw [this]; exact Polynomial.natDegree_linear_le
    rw [card_insertNone]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hnat)
  have E := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hvs hdeg)
  have hbasis : ∀ i, Polynomial.eval 0 (Lagrange.basis (insertNone U) v i) =
      ∏ j ∈ (insertNone U).erase i, (v i - v j)⁻¹ * (-(v j)) := by
    intro i
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]
  have hevalP : ∀ z, Polynomial.eval z P = ∏ j ∈ U, (1 - u j * z) := by
    intro z; simp [hP, Polynomial.eval_prod]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at E
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hbasis, hevalP] at E
  rw [sum_insertNone] at E
  have hen : (insertNone U).erase none = U.map Function.Embedding.some := by
    ext (_ | x) <;> simp
  have hes : ∀ k, (insertNone U).erase (some k) = insertNone (U.erase k) := by
    intro k; ext (_ | x) <;> simp
  rw [hen, prod_map] at E
  simp only [hes, prod_insertNone, hv, Option.elim_none, Option.elim_some,
    Function.Embedding.some_apply] at E
  simp only [mul_zero, sub_zero, prod_const_one] at E
  -- the node `-1`
  have hnone : (∏ j ∈ U, (1 - u j * -1)) * ∏ j ∈ U, ((-1 - u j)⁻¹ * -u j) = ∏ j ∈ U, u j := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hne : -1 - u j ≠ 0 := by
      intro h; exact h1 j hj (by linear_combination -h)
    field_simp
    ring
  -- the nodes `u_k`
  have hsome : ∀ k ∈ U, (∏ j ∈ U, (1 - u j * u k)) *
        ((u k - -1)⁻¹ * - -1 * ∏ j ∈ U.erase k, ((u k - u j)⁻¹ * -u j)) =
      (1 - u k) * ∏ j ∈ U.erase k, (u j * (1 - u k * u j) / (u j - u k)) := by
    intro k hk
    have hne : u k - -1 ≠ 0 := by
      intro h; exact h1 k hk (by linear_combination h)
    rw [← mul_prod_erase U _ hk]
    have e1 : (1 - u k * u k) * ((u k - -1)⁻¹ * - -1) = 1 - u k := by
      field_simp; ring
    have e2 : ∏ j ∈ U.erase k, (u j * (1 - u k * u j) / (u j - u k)) =
        (∏ j ∈ U.erase k, (1 - u j * u k)) * ∏ j ∈ U.erase k, ((u k - u j)⁻¹ * -u j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, show u j - u k = -(u k - u j) by ring, inv_neg]; ring
    rw [e2, ← e1]; ring
  rw [hnone, sum_congr rfl hsome] at E
  linear_combination -E

theorem piK_eq_q (β y z : K) : piK β y z = oplusK β y z * (1 + β * z) / (y - z) := by
  unfold piK ominusK; rw [div_div_eq_mul_div]

/-- Identity (b) of the proof of Lemma (Kchev). -/
theorem ident_b_q {ι : Type*} [DecidableEq ι] (β : K) (hβ : β ≠ 0) (U : Finset ι) (y : ι → K)
    (hinj : Set.InjOn y U) (h2 : ∀ k ∈ U, 2 + β * y k ≠ 0) :
    ∏ j ∈ U, (1 + β * y j) = 1 + β * ∑ k ∈ U, y k * ∏ j ∈ U.erase k, piK β (y k) (y j) := by
  have hinj' : Set.InjOn (fun j => 1 + β * y j) U := by
    intro a ha c hc h
    exact hinj ha hc (mul_left_cancel₀ hβ (add_left_cancel h))
  have L := lagr_q U (fun j => 1 + β * y j) hinj'
    (fun k hk h => h2 k hk (by linear_combination h))
  have hterm : ∀ k ∈ U, β * (y k * ∏ j ∈ U.erase k, piK β (y k) (y j)) =
      -((1 - (1 + β * y k)) * ∏ j ∈ U.erase k,
        ((1 + β * y j) * (1 - (1 + β * y k) * (1 + β * y j)) / ((1 + β * y j) - (1 + β * y k)))) := by
    intro k hk
    have : ∀ j ∈ U.erase k, piK β (y k) (y j) =
        (1 + β * y j) * (1 - (1 + β * y k) * (1 + β * y j)) / ((1 + β * y j) - (1 + β * y k)) := by
      intro j hj
      have hjk : y j ≠ y k := fun h => (mem_erase.mp hj).1 (hinj (mem_erase.mp hj).2 hk h)
      have h3 : y k - y j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
      have h4 : (1 + β * y j) - (1 + β * y k) ≠ 0 := by
        intro h; apply h3
        have : β * (y k - y j) = 0 := by linear_combination -h
        exact (mul_eq_zero.mp this).resolve_left hβ
      rw [piK_eq_q, div_eq_div_iff h3 h4]; unfold oplusK; ring
    rw [prod_congr rfl this]; ring
  rw [mul_sum, sum_congr rfl hterm, sum_neg_distrib, L]; ring

end KchevB


/-! ### Lemma (Kchev): identities (a), (c) -/

section KchevMain
variable {K : Type*} [Field K]

theorem one_add_oplus_q (β y z : K) : 1 + β * oplusK β y z = (1 + β * y) * (1 + β * z) := by
  unfold oplusK; ring

theorem facK_succ_q (β y : K) (b : ℕ → K) (k : ℕ) :
    facK β y b (k + 1) = facK β y b k * oplusK β y (b (k + 1)) := by
  unfold facK; rw [prod_range_succ]

/-- Identity (a). -/
theorem fac_step_q (β y : K) (b : ℕ → K) (k : ℕ) (hb : 1 + β * b (k + 1) ≠ 0) :
    (1 + β * y) * facK β y b k =
      (facK β y b k + β * facK β y b (k + 1)) / (1 + β * b (k + 1)) := by
  rw [eq_div_iff hb, facK_succ_q]
  have := one_add_oplus_q β y (b (k + 1))
  linear_combination (-(facK β y b k)) * this

theorem pi_sum_q (β y z : K) (hyz : y ≠ z) : piK β y z + piK β z y = -β * oplusK β y z := by
  have h1 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  rw [piK_eq_q, piK_eq_q, show z - y = -(y - z) by ring, div_neg]
  unfold oplusK; field_simp; ring

theorem pi_sum2_q (β y z c : K) (hyz : y ≠ z) :
    oplusK β y c * piK β y z + oplusK β z c * piK β z y = oplusK β y z := by
  have h1 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  rw [piK_eq_q, piK_eq_q, show z - y = -(y - z) by ring, div_neg]
  unfold oplusK; field_simp; ring

/-- The factors of a term of `GPt` that do not depend on `κ`. -/
noncomputable def Wq (β : K) (x : Fin n → K) {m : ℕ} (a : Fin m ↪ Fin n) : K :=
  (∏ i, ∏ i', if i < i' then piK β (x (a i)) (x (a i')) else 1) *
    ∏ i, ∏ j, if j ∈ Set.range a then 1 else piK β (x (a i)) (x j)

/-- `GP~_κ` for a sequence `κ` of length `m` (given as a function on `ℕ`). -/
noncomputable def Gq (β : K) (x : Fin n → K) (b : ℕ → K) (m : ℕ) (κ : ℕ → ℕ) : K :=
  ∑ a : Fin m ↪ Fin n, Wq β x a * ∏ i : Fin m, facK β (x (a i)) b (κ i)

theorem GPt_eq_Gq (β : K) (x : Fin n → K) (b : ℕ → K) (l : List ℕ) (κ : ℕ → ℕ)
    (hκ : ∀ i, i < l.length → κ i = l.getD i 0) : GPt β x b l = Gq β x b l.length κ := by
  unfold GPt Gq Wq
  refine sum_congr rfl fun a _ => ?_
  have : ∏ i, facK β (x (a i)) b (l.get i) = ∏ i : Fin l.length, facK β (x (a i)) b (κ i) := by
    refine prod_congr rfl fun i _ => ?_
    rw [hκ i i.isLt, List.getD_eq_getElem _ _ i.isLt]; rfl
  rw [this]; ring

/-- `Wq` without the pair factor of the rows `p < q`. -/
noncomputable def Qq (β : K) (x : Fin n → K) {m : ℕ} (p q : Fin m) (a : Fin m ↪ Fin n) : K :=
  (∏ j, ∏ j', if j < j' ∧ ¬(j = p ∧ j' = q) then piK β (x (a j)) (x (a j')) else 1) *
    ∏ j, ∏ l, if l ∈ Set.range a then 1 else piK β (x (a j)) (x l)

theorem Wq_split_q (β : K) (x : Fin n → K) {m : ℕ} (p q : Fin m) (hpq : p < q)
    (a : Fin m ↪ Fin n) : Wq β x a = piK β (x (a p)) (x (a q)) * Qq β x p q a := by
  unfold Wq Qq
  rw [← mul_assoc]
  congr 1
  have hpt : ∀ j j' : Fin m, (if j < j' then piK β (x (a j)) (x (a j')) else 1) =
      (if j = p then (if j' = q then piK β (x (a p)) (x (a q)) else 1) else 1) *
        (if j < j' ∧ ¬(j = p ∧ j' = q) then piK β (x (a j)) (x (a j')) else 1) := by
    intro j j'
    by_cases h1 : j = p
    · by_cases h2 : j' = q
      · subst h1; subst h2; simp [hpq]
      · simp [h1, h2]
    · simp [h1]
  simp only [hpt, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  congr 1
  simp [Finset.prod_ite_eq']

theorem swap_val_q {m : ℕ} (p q t : Fin m) :
    ((Equiv.swap p q) t).val =
      if t.val = p.val then q.val else if t.val = q.val then p.val else t.val := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

theorem Qq_swap_q (β : K) (x : Fin n → K) {m : ℕ} (p q : Fin m) (hpq : p.val + 1 = q.val)
    (a : Fin m ↪ Fin n) :
    Qq β x p q ((Equiv.swap p q).toEmbedding.trans a) = Qq β x p q a := by
  unfold Qq
  have hg : ∀ j, ((Equiv.swap p q).toEmbedding.trans a) j = a (Equiv.swap p q j) := fun j => rfl
  have hr : ∀ l, l ∈ Set.range ((Equiv.swap p q).toEmbedding.trans a) ↔ l ∈ Set.range a := by
    intro l
    constructor
    · rintro ⟨t, ht⟩; exact ⟨Equiv.swap p q t, ht⟩
    · rintro ⟨t, ht⟩; exact ⟨Equiv.swap p q t, by rw [hg, Equiv.swap_apply_self]; exact ht⟩
  have hcond : ∀ j j' : Fin m,
      (Equiv.swap p q j < Equiv.swap p q j' ∧ ¬(Equiv.swap p q j = p ∧ Equiv.swap p q j' = q)) ↔
        (j < j' ∧ ¬(j = p ∧ j' = q)) := by
    intro j j'
    simp only [Fin.lt_def, Fin.ext_iff, swap_val_q]
    split_ifs <;> omega
  simp only [hg, hr]
  congr 1
  · refine Fintype.prod_equiv (Equiv.swap p q) _ _ fun j =>
      Fintype.prod_equiv (Equiv.swap p q) _ _ fun j' => ?_
    simp only [hcond]
  · exact Fintype.prod_equiv (Equiv.swap p q) _ _ fun j => rfl

/-- Identity (c): equal consecutive entries. -/
theorem Gq_swap_q (β : K) (x : Fin n → K) (b : ℕ → K) (hx : Function.Injective x) (m : ℕ)
    (κ : ℕ → ℕ) (i : ℕ) (hi : i + 1 < m) (hκ : κ i = κ (i + 1)) :
    Gq β x b m κ + β * Gq β x b m (fun j => κ j + if j = i then 1 else 0) = 0 := by
  classical
  have hi0 : i < m := by omega
  have hpq : (⟨i, hi0⟩ : Fin m) < ⟨i + 1, hi⟩ := by simp [Fin.lt_def]
  have hne : (⟨i, hi0⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := ne_of_lt hpq
  have hΦ' : ∀ a : Fin m ↪ Fin n,
      ∏ j : Fin m, facK β (x (a j)) b (κ j + if (j : ℕ) = i then 1 else 0) =
        oplusK β (x (a ⟨i, hi0⟩)) (b (κ i + 1)) * ∏ j : Fin m, facK β (x (a j)) b (κ j) := by
    intro a
    have : ∀ j : Fin m, facK β (x (a j)) b (κ j + if (j : ℕ) = i then 1 else 0) =
        facK β (x (a j)) b (κ j) *
          (if j = ⟨i, hi0⟩ then oplusK β (x (a ⟨i, hi0⟩)) (b (κ i + 1)) else 1) := by
      intro j
      by_cases hj : j = ⟨i, hi0⟩
      · subst hj; simp [facK_succ_q]
      · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
        simp [this, hj]
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]; ring
  unfold Gq
  rw [mul_sum, ← sum_add_distrib]
  apply Finset.sum_ninvolution (fun a => (Equiv.swap (⟨i, hi0⟩ : Fin m) ⟨i + 1, hi⟩).toEmbedding.trans a)
  · intro a
    set a' := (Equiv.swap (⟨i, hi0⟩ : Fin m) ⟨i + 1, hi⟩).toEmbedding.trans a with ha'
    have hp : a' ⟨i, hi0⟩ = a ⟨i + 1, hi⟩ := by simp [ha']
    have hq : a' ⟨i + 1, hi⟩ = a ⟨i, hi0⟩ := by simp [ha']
    have A3 : ∏ j : Fin m, facK β (x (a' j)) b (κ j) = ∏ j : Fin m, facK β (x (a j)) b (κ j) := by
      refine Fintype.prod_equiv (Equiv.swap (⟨i, hi0⟩ : Fin m) ⟨i + 1, hi⟩) _ _ fun j => ?_
      have hk : κ (Equiv.swap (⟨i, hi0⟩ : Fin m) ⟨i + 1, hi⟩ j) = κ j := by
        rw [swap_val_q]; simp only
        split_ifs with h1 h2
        · rw [h1]; exact hκ.symm
        · rw [h2]; exact hκ
        · rfl
      rw [hk]; rfl
    have hyz : x (a ⟨i, hi0⟩) ≠ x (a ⟨i + 1, hi⟩) := fun h => hne (a.injective (hx h))
    rw [hΦ' a, hΦ' a', A3, Wq_split_q β x _ _ hpq a, Wq_split_q β x _ _ hpq a',
      Qq_swap_q β x _ _ rfl a, hp, hq]
    linear_combination
      (Qq β x ⟨i, hi0⟩ ⟨i + 1, hi⟩ a * ∏ j : Fin m, facK β (x (a j)) b (κ j)) *
          pi_sum_q β _ _ hyz +
        (β * Qq β x ⟨i, hi0⟩ ⟨i + 1, hi⟩ a * ∏ j : Fin m, facK β (x (a j)) b (κ j)) *
          pi_sum2_q β _ _ (b (κ i + 1)) hyz
  · intro a _ h
    have := congrArg (fun e : Fin m ↪ Fin n => e ⟨i, hi0⟩) h
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at this
    exact hne (a.injective this).symm
  · intro a; exact mem_univ _
  · intro a
    ext j
    simp

/-! ### Lemma (Kchev): multiplying by `∏ (1 + β x_i)` -/

/-- `κ + e_A`. -/
def kap (κ : ℕ → ℕ) (A : Finset ℕ) : ℕ → ℕ := fun i => κ i + if i ∈ A then 1 else 0

theorem sum_fin_powerset_q {M : Type*} [AddCommMonoid M] (r : ℕ) (h : Finset ℕ → M) :
    ∑ t : Finset (Fin r), h (t.map Fin.valEmbedding) = ∑ A ∈ (range r).powerset, h A := by
  classical
  refine Finset.sum_bij (fun t _ => t.map Fin.valEmbedding) ?_ ?_ ?_ ?_
  · intro t _
    rw [mem_powerset]; intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact mem_range.mpr j.isLt
  · intro t _ t' _ h; exact Finset.map_injective _ h
  · intro A hA
    rw [mem_powerset] at hA
    refine ⟨univ.filter (fun j : Fin r => (j : ℕ) ∈ A), mem_univ _, ?_⟩
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi; exact ⟨⟨i, mem_range.mp (hA hi)⟩, hi, rfl⟩
  · intro t _; rfl

theorem astep_q (β : K) (x : Fin n → K) (b : ℕ → K) (hβb : ∀ k, 1 + β * b k ≠ 0) (r : ℕ)
    (κ : ℕ → ℕ) (a : Fin r ↪ Fin n) :
    ∏ i : Fin r, ((1 + β * x (a i)) * facK β (x (a i)) b (κ i)) =
      (∏ i ∈ range r, (1 + β * b (κ i + 1)))⁻¹ *
        ∑ A ∈ (range r).powerset, β ^ A.card * ∏ i : Fin r, facK β (x (a i)) b (kap κ A i) := by
  classical
  have h1 : ∀ i : Fin r, (1 + β * x (a i)) * facK β (x (a i)) b (κ i) =
      (β * facK β (x (a i)) b (κ i + 1) + facK β (x (a i)) b (κ i)) / (1 + β * b (κ i + 1)) :=
    fun i => by rw [fac_step_q β _ b _ (hβb _), add_comm]
  simp only [h1]
  rw [prod_div_distrib, Fintype.prod_add, ← Finset.prod_range (fun i => 1 + β * b (κ i + 1)),
    div_eq_inv_mul]
  congr 1
  rw [← sum_fin_powerset_q r (fun A => β ^ A.card * ∏ i : Fin r, facK β (x (a i)) b (kap κ A i))]
  refine sum_congr rfl fun t _ => ?_
  have hmem : ∀ i : Fin r, (i : ℕ) ∈ t.map Fin.valEmbedding ↔ i ∈ t :=
    fun i => Finset.mem_map' Fin.valEmbedding
  have e1 : ∀ i ∈ t, facK β (x (a i)) b (kap κ (t.map Fin.valEmbedding) i) =
      facK β (x (a i)) b (κ i + 1) := by
    intro i hi; simp only [kap, (hmem i).mpr hi, if_true]
  have e2 : ∀ i ∈ tᶜ, facK β (x (a i)) b (kap κ (t.map Fin.valEmbedding) i) =
      facK β (x (a i)) b (κ i) := by
    intro i hi
    have : ¬ (i : ℕ) ∈ t.map Fin.valEmbedding := fun h => (mem_compl.mp hi) ((hmem i).mp h)
    simp only [kap, this, if_false, add_zero]
  rw [prod_mul_distrib, prod_const, card_map,
    ← Finset.prod_mul_prod_compl t (fun i => facK β (x (a i)) b (kap κ (t.map Fin.valEmbedding) i)),
    prod_congr rfl e1, prod_congr rfl e2]
  ring

/-- Extend an injective map by one more value. -/
def extq {r : ℕ} (a : Fin r ↪ Fin n) (k : Fin n) (hk : k ∉ Set.range a) : Fin (r + 1) ↪ Fin n :=
  ⟨Fin.snoc (α := fun _ => Fin n) a k, by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨j, h.symm⟩ hk
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨i, h⟩ hk
      | cast j =>
        simp only [Fin.snoc_castSucc] at h
        rw [a.injective h]⟩

theorem extq_cast {r : ℕ} (a : Fin r ↪ Fin n) (k : Fin n) (hk : k ∉ Set.range a) (i : Fin r) :
    extq a k hk (Fin.castSucc i) = a i := by
  show Fin.snoc (α := fun _ => Fin n) (⇑a) k (Fin.castSucc i) = a i
  simp

theorem extq_last {r : ℕ} (a : Fin r ↪ Fin n) (k : Fin n) (hk : k ∉ Set.range a) :
    extq a k hk (Fin.last r) = k := by
  show Fin.snoc (α := fun _ => Fin n) (⇑a) k (Fin.last r) = k
  simp

theorem range_extq {r : ℕ} (a : Fin r ↪ Fin n) (k : Fin n) (hk : k ∉ Set.range a) (l : Fin n) :
    l ∈ Set.range (extq a k hk) ↔ l ∈ Set.range a ∨ l = k := by
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => right; exact extq_last a k hk
    | cast i => left; exact ⟨i, (extq_cast a k hk i).symm⟩
  · rintro (⟨i, rfl⟩ | h)
    · exact ⟨Fin.castSucc i, extq_cast a k hk i⟩
    · rw [h]; exact ⟨Fin.last r, extq_last a k hk⟩

theorem Wq_extq (β : K) (x : Fin n → K) {r : ℕ} (a : Fin r ↪ Fin n) (k : Fin n)
    (hk : k ∉ Set.range a) :
    Wq β x (extq a k hk) = Wq β x a *
      ∏ j ∈ (univ.filter (fun j => j ∉ Set.range a)).erase k, piK β (x k) (x j) := by
  classical
  unfold Wq
  simp only [Fin.prod_univ_castSucc, extq_cast, extq_last, range_extq, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, if_true]
  have hlast : ∀ i' : Fin r, ¬ (Fin.last r < Fin.castSucc i') := fun i' =>
    not_lt.mpr (Fin.le_last _)
  simp only [hlast, if_false, lt_irrefl, prod_const_one, mul_one]
  have h2 : ∀ i : Fin r, (∏ j, if j ∈ Set.range a then 1 else piK β (x (a i)) (x j)) =
      piK β (x (a i)) (x k) * ∏ j, if j ∈ Set.range a ∨ j = k then 1 else piK β (x (a i)) (x j) := by
    intro i
    have : ∀ j, (if j ∈ Set.range a then 1 else piK β (x (a i)) (x j)) =
        (if j = k then piK β (x (a i)) (x k) else 1) *
          (if j ∈ Set.range a ∨ j = k then 1 else piK β (x (a i)) (x j)) := by
      intro j
      by_cases hj : j = k
      · subst hj; simp [hk]
      · by_cases hr : j ∈ Set.range a <;> simp [hj, hr]
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have h3 : (∏ j, if j ∈ Set.range a ∨ j = k then 1 else piK β (x k) (x j)) =
      ∏ j ∈ (univ.filter (fun j => j ∉ Set.range a)).erase k, piK β (x k) (x j) := by
    rw [prod_ite, prod_const_one, one_mul]
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, not_or]
    tauto
  simp only [h2, h3, prod_mul_distrib]
  ring

theorem sum_extq {M : Type*} [AddCommMonoid M] (r : ℕ) (f : (Fin (r + 1) ↪ Fin n) → M) :
    ∑ a' : Fin (r + 1) ↪ Fin n, f a' =
      ∑ a : Fin r ↪ Fin n, ∑ k ∈ (univ.filter (fun j => j ∉ Set.range a)).attach,
        f (extq a k.1 (mem_filter.mp k.2).2) := by
  classical
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => extq p.1 p.2.1 (mem_filter.mp p.2.2).2) ?_ ?_ ?_ ?_
  · intro p _; exact mem_univ _
  · rintro ⟨a, k⟩ _ ⟨a', k'⟩ _ h
    have ha : a = a' := by
      ext i
      have := congrArg (fun e : Fin (r + 1) ↪ Fin n => e (Fin.castSucc i)) h
      simp only [extq_cast] at this
      rw [this]
    subst ha
    have hkk : k.1 = k'.1 := by
      have := congrArg (fun e : Fin (r + 1) ↪ Fin n => e (Fin.last r)) h
      simpa only [extq_last] using this
    rw [Subtype.ext hkk]
  · intro a' _
    have hk : a' (Fin.last r) ∉ Set.range (Fin.castSuccEmb.trans a') := by
      rintro ⟨i, hi⟩
      have := a'.injective hi
      exact (Fin.castSucc_lt_last i).ne this
    refine ⟨⟨Fin.castSuccEmb.trans a', ⟨a' (Fin.last r), mem_filter.mpr ⟨mem_univ _, hk⟩⟩⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_attach _ _⟩, ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last => rw [extq_last]
    | cast i => rw [extq_cast]; rfl
  · intro p _; rfl

/-- Multiplying `GP~_κ` by `∏ (1 + β x_i)`: identities (a) and (b). -/
theorem Gq_expand_q (β : K) (x : Fin n → K) (b : ℕ → K) (hβ : β ≠ 0) (hb1 : b 1 = 0)
    (hx : Function.Injective x) (h2 : ∀ i, 2 + β * x i ≠ 0) (hβb : ∀ k, 1 + β * b k ≠ 0)
    (r : ℕ) (κ : ℕ → ℕ) (hκr : κ r = 0) :
    (∏ i, (1 + β * x i)) * Gq β x b r κ =
      (∏ i ∈ range r, (1 + β * b (κ i + 1)))⁻¹ *
        ∑ A ∈ (range r).powerset, β ^ A.card *
          (Gq β x b r (kap κ A) + β * Gq β x b (r + 1) (kap κ (insert r A))) := by
  classical
  have hterm : ∀ a : Fin r ↪ Fin n,
      (∏ i, (1 + β * x i)) * (Wq β x a * ∏ i : Fin r, facK β (x (a i)) b (κ i)) =
        (∏ i ∈ range r, (1 + β * b (κ i + 1)))⁻¹ *
          ∑ A ∈ (range r).powerset, β ^ A.card *
            (Wq β x a * ∏ i : Fin r, facK β (x (a i)) b (kap κ A i) +
              β * ∑ k ∈ (univ.filter (fun j => j ∉ Set.range a)).attach,
                Wq β x (extq a k.1 (mem_filter.mp k.2).2) *
                  ∏ i : Fin (r + 1),
                    facK β (x (extq a k.1 (mem_filter.mp k.2).2 i)) b (kap κ (insert r A) i)) := by
    intro a
    have hP : ∏ i, (1 + β * x i) = (∏ i : Fin r, (1 + β * x (a i))) *
        ∏ j ∈ univ.filter (fun j => j ∉ Set.range a), (1 + β * x j) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun j => j ∈ Set.range a)]
      congr 1
      have : univ.filter (fun j => j ∈ Set.range a) = univ.map a := by
        ext j; simp [Set.mem_range]
      rw [this, prod_map]
    have hb := ident_b_q β hβ (univ.filter (fun j => j ∉ Set.range a)) x hx.injOn (fun k _ => h2 k)
    have hk : ∀ (A : Finset ℕ) (k : {j // j ∈ univ.filter (fun j => j ∉ Set.range a)}),
        Wq β x (extq a k.1 (mem_filter.mp k.2).2) *
            ∏ i : Fin (r + 1),
              facK β (x (extq a k.1 (mem_filter.mp k.2).2 i)) b (kap κ (insert r A) i) =
          Wq β x a * (∏ i : Fin r, facK β (x (a i)) b (kap κ A i)) *
            (x k.1 * ∏ j ∈ (univ.filter (fun j => j ∉ Set.range a)).erase k.1,
              piK β (x k.1) (x j)) := by
      intro A k
      rw [Wq_extq, Fin.prod_univ_castSucc]
      simp only [extq_cast, extq_last]
      have e1 : ∀ i : Fin r, kap κ (insert r A) (Fin.castSucc i : Fin (r + 1)) = kap κ A i := by
        intro i
        have : (i : ℕ) ≠ r := i.isLt.ne
        simp [kap, this]
      have e2 : kap κ (insert r A) (Fin.last r : Fin (r + 1)) = 1 := by
        simp [kap, hκr]
      have e3 : facK β (x k.1) b 1 = x k.1 := by
        simp [facK, oplusK, hb1]
      simp only [e1, e2, e3]
      ring
    set S := ∑ k ∈ univ.filter (fun j => j ∉ Set.range a),
      x k * ∏ j ∈ (univ.filter (fun j => j ∉ Set.range a)).erase k, piK β (x k) (x j) with hS
    have hin : ∀ A : Finset ℕ,
        ∑ k ∈ (univ.filter (fun j => j ∉ Set.range a)).attach,
          Wq β x (extq a k.1 (mem_filter.mp k.2).2) *
            ∏ i : Fin (r + 1),
              facK β (x (extq a k.1 (mem_filter.mp k.2).2 i)) b (kap κ (insert r A) i) =
        Wq β x a * (∏ i : Fin r, facK β (x (a i)) b (kap κ A i)) * S := by
      intro A
      simp only [hk]
      rw [← mul_sum, hS]
      congr 1
      exact sum_attach _ (fun k => x k *
        ∏ j ∈ (univ.filter (fun j => j ∉ Set.range a)).erase k, piK β (x k) (x j))
    have h4 : ∀ A : Finset ℕ, β ^ A.card *
        (Wq β x a * ∏ i : Fin r, facK β (x (a i)) b (kap κ A i) +
          β * (Wq β x a * (∏ i : Fin r, facK β (x (a i)) b (kap κ A i)) * S)) =
        (Wq β x a * (1 + β * S)) * (β ^ A.card * ∏ i : Fin r, facK β (x (a i)) b (kap κ A i)) :=
      fun A => by ring
    simp only [hin, h4, ← mul_sum]
    rw [hP, hb]
    calc (∏ i : Fin r, (1 + β * x (a i))) * (1 + β * S) *
          (Wq β x a * ∏ i : Fin r, facK β (x (a i)) b (κ i))
        = Wq β x a * (∏ i : Fin r, ((1 + β * x (a i)) * facK β (x (a i)) b (κ i))) *
          (1 + β * S) := by
          rw [prod_mul_distrib]; ring
      _ = _ := by
          rw [astep_q β x b hβb r κ a]; ring
  unfold Gq
  rw [mul_sum, sum_congr rfl fun a _ => hterm a, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_extq]

/-! ### Lemma (Kchev): cancellation of the bad sets -/

theorem Gq_zero_q (β : K) (x : Fin n → K) (b : ℕ → K) (m : ℕ) (κ : ℕ → ℕ) (h : n < m) :
    Gq β x b m κ = 0 := by
  haveI : IsEmpty (Fin m ↪ Fin n) := ⟨fun a => by
    have := Fintype.card_le_of_embedding a
    simp only [Fintype.card_fin] at this; omega⟩
  unfold Gq
  simp

/-- Toggle `j` in `A`. -/
def togq (A : Finset ℕ) (j : ℕ) : Finset ℕ := if j ∈ A then A.erase j else insert j A

theorem mem_togq_of_ne {A : Finset ℕ} {j t : ℕ} (h : t ≠ j) : t ∈ togq A j ↔ t ∈ A := by
  unfold togq; split_ifs <;> simp [h]

theorem self_mem_togq (A : Finset ℕ) (j : ℕ) : j ∈ togq A j ↔ j ∉ A := by
  unfold togq; by_cases h : j ∈ A <;> simp [h]

theorem togq_togq (A : Finset ℕ) (j : ℕ) : togq (togq A j) j = A := by
  ext t
  by_cases h : t = j
  · subst h; rw [self_mem_togq, self_mem_togq, not_not]
  · rw [mem_togq_of_ne h, mem_togq_of_ne h]

theorem togq_ne (A : Finset ℕ) (j : ℕ) : togq A j ≠ A := by
  intro h
  have := self_mem_togq A j
  rw [h] at this
  by_cases hj : j ∈ A
  · exact (this.mp hj) hj
  · exact hj (this.mpr hj)

theorem bump_pairwise_q (μ : SP) {i : ℕ} (h1 : i ≤ μ.len)
    (h3 : 0 < i → μ.part i + 1 < μ.part (i - 1)) : (bump μ.parts i).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_bump_q _ _ h1, getD_bump_q _ _ h1]
  have hbl : b ≤ μ.len := by
    rw [length_bump_q] at hb; simp only [SP.len] at h1 ⊢; split_ifs at hb <;> omega
  have g := gap_q μ (b - a) a (by omega)
  rw [show a + (b - a) = b by omega] at g
  simp only [SP.part] at g h3
  by_cases hb2 : b = a + 1
  · subst hb2
    by_cases hbi : a + 1 = i
    · subst hbi
      have := h3 (by omega)
      simp only [Nat.add_sub_cancel] at this
      split_ifs <;> omega
    · split_ifs <;> omega
  · split_ifs <;> omega

/-- Identity (c) for the two sets `B ∌ j` and `B ∪ {j}`, when `j + 1 ∈ B` and the rows `j`, `j + 1`
  of `κ + e_B` are equal. -/
theorem pair_cancel_q (β : K) (x : Fin n → K) (b : ℕ → K) (hx : Function.Injective x) (r : ℕ)
    (κ : ℕ → ℕ) (B : Finset ℕ) (j : ℕ) (hjB : j ∉ B) (hiB : j + 1 ∈ B) (hjr : j + 1 ≤ r)
    (hκj : κ j = κ (j + 1) + 1) :
    β ^ B.card * Gq β x b (r + if r ∈ B then 1 else 0) (kap κ B) +
      β ^ (insert j B).card *
        Gq β x b (r + if r ∈ insert j B then 1 else 0) (kap κ (insert j B)) = 0 := by
  have hrj : r ≠ j := by omega
  have hC : kap κ (insert j B) = fun t => kap κ B t + if t = j then 1 else 0 := by
    funext t
    by_cases h : t = j
    · subst h; simp [kap, hjB]
    · simp [kap, h]
  have hm : j + 1 < r + if r ∈ B then 1 else 0 := by
    by_cases h : j + 1 = r
    · rw [← h, if_pos hiB]; omega
    · split_ifs <;> omega
  have heq : kap κ B j = kap κ B (j + 1) := by
    simp [kap, hjB, hiB, hκj]
  have hsw := Gq_swap_q β x b hx _ (kap κ B) j hm heq
  rw [card_insert_of_notMem hjB, pow_succ, hC]
  simp only [mem_insert, hrj, false_or]
  linear_combination β ^ B.card * hsw

/-- **Lemma (Kchev)** at a point of a field where the denominators do not vanish
  (and `β ≠ 0`, `2 + β x_i ≠ 0`, which the proof of identity (b) uses). -/
theorem kchev_field_q (β : K) (x : Fin n → K) (b : ℕ → K) (hβ : β ≠ 0)
    (hb : b 1 = 0) (hx : Function.Injective x) (h2 : ∀ i, 2 + β * x i ≠ 0)
    (hβb : ∀ k, 1 + β * b k ≠ 0) (μ : SP) (hμ : μ.len ≤ n) :
    (∏ i, (1 + β * x i)) * GPt β x b μ.parts =
      (∏ i ∈ range μ.len, (1 + β * b (μ.part i + 1)))⁻¹ *
        ∑ A ∈ (addRows n μ.parts).powerset, β ^ A.card * GPt β x b (addBoxes μ.parts A) := by
  classical
  have hκr : μ.part μ.len = 0 := part_eq_zero_q μ le_rfl
  have hgap : ∀ i, 0 < i → i ≤ μ.len → μ.part i + 1 ≤ μ.part (i - 1) := by
    intro i h0 hi
    have := gap_q μ 1 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  set N := (range (μ.len + 1)).filter (fun i => 0 < i ∧ μ.part (i - 1) = μ.part i + 1) with hN
  set T : Finset ℕ → K := fun A =>
    Gq β x b (μ.len + if μ.len ∈ A then 1 else 0) (kap μ.part A) with hT
  have hE := Gq_expand_q β x b hβ hb hx h2 hβb μ.len μ.part hκr
  rw [GPt_eq_Gq β x b μ.parts μ.part (fun i _ => rfl)]
  rw [show μ.parts.length = μ.len from rfl, hE]
  congr 1
  have h1 : ∑ A ∈ (range μ.len).powerset, β ^ A.card *
        (Gq β x b μ.len (kap μ.part A) + β * Gq β x b (μ.len + 1) (kap μ.part (insert μ.len A))) =
      ∑ A ∈ (range (μ.len + 1)).powerset, β ^ A.card * T A := by
    rw [Finset.range_add_one, sum_powerset_insert (by simp), ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have hrA : μ.len ∉ A := fun h => by have := mem_powerset.mp hA h; simp at this
    simp only [hT, hrA, if_false, add_zero, mem_insert_self, if_true, card_insert_of_notMem hrA,
      pow_succ]
    ring
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun A => ∀ i ∈ A, i ∉ N)]
  -- the bad sets cancel
  have hbad : ∑ A ∈ (range (μ.len + 1)).powerset.filter (fun A => ¬ ∀ i ∈ A, i ∉ N),
      β ^ A.card * T A = 0 := by
    set I : Finset ℕ → ℕ := fun A => if h : (A ∩ N).Nonempty then (A ∩ N).max' h else 0 with hI
    have hIs : ∀ A, (A ∩ N).Nonempty → I A ∈ A ∧ I A ∈ N ∧ ∀ t ∈ A, t ∈ N → t ≤ I A := by
      intro A h
      have e : I A = (A ∩ N).max' h := by simp only [hI, dif_pos h]
      have hm := (A ∩ N).max'_mem h
      rw [← e] at hm
      refine ⟨(mem_inter.mp hm).1, (mem_inter.mp hm).2, fun t ht htN => ?_⟩
      rw [e]; exact le_max' _ _ (mem_inter.mpr ⟨ht, htN⟩)
    have hNs : ∀ i, i ∈ N → 0 < i ∧ i ≤ μ.len ∧ μ.part (i - 1) = μ.part i + 1 := by
      intro i hi
      rw [hN, mem_filter, mem_range] at hi
      exact ⟨hi.2.1, by omega, hi.2.2⟩
    have hbadne : ∀ A, A ∈ (range (μ.len + 1)).powerset.filter (fun A => ¬ ∀ i ∈ A, i ∉ N) →
        (A ∩ N).Nonempty := by
      intro A hA
      have := (mem_filter.mp hA).2
      push_neg at this
      obtain ⟨i, hi, hiN⟩ := this
      exact ⟨i, mem_inter.mpr ⟨hi, hiN⟩⟩
    have hinv : ∀ A, (A ∩ N).Nonempty →
        (togq A (I A - 1) ∩ N).Nonempty ∧ I (togq A (I A - 1)) = I A := by
      intro A h
      obtain ⟨h1', h2', h3'⟩ := hIs A h
      have hpos := (hNs _ h2').1
      have hmem : I A ∈ togq A (I A - 1) := (mem_togq_of_ne (by omega)).mpr h1'
      have hne' : (togq A (I A - 1) ∩ N).Nonempty := ⟨I A, mem_inter.mpr ⟨hmem, h2'⟩⟩
      refine ⟨hne', le_antisymm ?_ ((hIs _ hne').2.2 _ hmem h2')⟩
      obtain ⟨g1, g2, _⟩ := hIs _ hne'
      by_cases ht : I (togq A (I A - 1)) = I A - 1
      · omega
      · exact h3' _ ((mem_togq_of_ne ht).mp g1) g2
    apply Finset.sum_involution (fun A _ => togq A (I A - 1))
    · intro A hA
      have h := hbadne A hA
      obtain ⟨h1', h2', _⟩ := hIs A h
      obtain ⟨hpos, hle, hκ⟩ := hNs _ h2'
      have hAsub := mem_powerset.mp (mem_filter.mp hA).1
      have hi1 : I A - 1 + 1 = I A := by omega
      by_cases hj : I A - 1 ∈ A
      · -- `A = insert j B`, `B = A.erase j`
        have hB := pair_cancel_q β x b hx μ.len μ.part (A.erase (I A - 1)) (I A - 1)
          (notMem_erase _ _) (by rw [hi1]; exact mem_erase.mpr ⟨by omega, h1'⟩) (by omega)
          (by rw [hi1]; exact hκ)
        rw [insert_erase hj] at hB
        have e : togq A (I A - 1) = A.erase (I A - 1) := by unfold togq; rw [if_pos hj]
        rw [e]
        linear_combination hB
      · have hB := pair_cancel_q β x b hx μ.len μ.part A (I A - 1) hj (by rw [hi1]; exact h1')
          (by omega) (by rw [hi1]; exact hκ)
        have e : togq A (I A - 1) = insert (I A - 1) A := by unfold togq; rw [if_neg hj]
        rw [e]
        exact hB
    · intro A _ _; exact togq_ne A _
    · intro A hA
      have h := hbadne A hA
      obtain ⟨h1', h2', _⟩ := hIs A h
      obtain ⟨hpos, hle, _⟩ := hNs _ h2'
      have hAsub := mem_powerset.mp (mem_filter.mp hA).1
      rw [mem_filter, mem_powerset]
      refine ⟨fun t ht => ?_, fun hall => ?_⟩
      · by_cases htj : t = I A - 1
        · rw [htj, mem_range]; omega
        · exact hAsub ((mem_togq_of_ne htj).mp ht)
      · exact hall (I A) ((mem_togq_of_ne (by omega)).mpr h1') h2'
    · intro A hA
      show togq (togq A (I A - 1)) (I (togq A (I A - 1)) - 1) = A
      rw [(hinv A (hbadne A hA)).2, togq_togq]
  -- the good sets are the subsets of `addRows`, up to zero terms
  have hgood : ∑ A ∈ (range (μ.len + 1)).powerset.filter (fun A => ∀ i ∈ A, i ∉ N),
        β ^ A.card * T A =
      ∑ A ∈ (addRows n μ.parts).powerset, β ^ A.card * GPt β x b (addBoxes μ.parts A) := by
    have hAR : addRows n μ.parts ⊆ range (μ.len + 1) := filter_subset _ _
    have hTA : ∀ A ∈ (addRows n μ.parts).powerset,
        β ^ A.card * GPt β x b (addBoxes μ.parts A) = β ^ A.card * T A := by
      intro A hA
      have hAr := (mem_powerset.mp hA).trans hAR
      rw [GPt_eq_Gq β x b (addBoxes μ.parts A) (kap μ.part A)
        (fun i _ => by rw [getD_addBoxes_q μ.parts A hAr]; rfl), length_addBoxes_q]
      rfl
    rw [sum_congr rfl hTA]
    symm
    apply sum_subset
    · intro A hA
      rw [mem_powerset] at hA
      rw [mem_filter, mem_powerset]
      refine ⟨hA.trans hAR, fun i hi hiN => ?_⟩
      have h3 : 0 < i → μ.part i + 1 < μ.part (i - 1) := (addRows_spec_q n μ.parts (hA hi)).2.1
      rw [hN, mem_filter] at hiN
      have := h3 hiN.2.1
      omega
    · intro A hA hnot
      rw [mem_filter, mem_powerset] at hA
      rw [mem_powerset] at hnot
      obtain ⟨i, hiA, hi⟩ := not_subset.mp hnot
      have hir : i ≤ μ.len := by have := hA.1 hiA; rw [mem_range] at this; omega
      have hiN := hA.2 i hiA
      have h3 : 0 < i → μ.part i + 1 < μ.part (i - 1) := by
        intro h0
        have g := hgap i h0 hir
        have : μ.part (i - 1) ≠ μ.part i + 1 := fun h =>
          hiN (by rw [hN, mem_filter, mem_range]; exact ⟨by omega, h0, h⟩)
        omega
      have hrn : i = μ.len ∧ n < μ.len + 1 := by
        by_contra hcon
        apply hi
        simp only [addRows, mem_filter, mem_range]
        refine ⟨by simp only [SP.len] at hir; omega, bump_pairwise_q μ hir h3, ?_⟩
        rw [length_bump_q]
        simp only [SP.len] at hir hμ hcon ⊢
        split_ifs <;> omega
      have hrA : μ.len ∈ A := by rw [← hrn.1]; exact hiA
      simp only [hT, hrA, if_true]
      rw [Gq_zero_q β x b _ _ hrn.2, mul_zero]
  rw [hbad, add_zero, hgood]

end KchevMain

theorem kpoly_ne_q {n : ℕ} (a c : KVar n) :
    (algebraMap (MvPolynomial (KVar n) ℚ) (KField n))
      (1 + MvPolynomial.X a * MvPolynomial.X c) ≠ 0 := by
  intro h
  have h0 : (1 + MvPolynomial.X a * MvPolynomial.X c : MvPolynomial (KVar n) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n)
    rw [h, map_zero]
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
  simp at this

theorem kpoly2_ne_q {n : ℕ} (a c : KVar n) :
    (2 : KField n) + (algebraMap (MvPolynomial (KVar n) ℚ) (KField n)) (MvPolynomial.X a) *
      (algebraMap (MvPolynomial (KVar n) ℚ) (KField n)) (MvPolynomial.X c) ≠ 0 := by
  intro h
  have e : (algebraMap (MvPolynomial (KVar n) ℚ) (KField n)) (MvPolynomial.C 2) = 2 := by
    rw [show (MvPolynomial.C 2 : MvPolynomial (KVar n) ℚ) = 2 from map_ofNat _ 2, map_ofNat]
  have h0 : (MvPolynomial.C 2 + MvPolynomial.X a * MvPolynomial.X c : MvPolynomial (KVar n) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n)
    rw [map_add, map_mul, e, h, map_zero]
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
  simp at this

theorem lem_Kchev_q {n : ℕ} (μ : SP) (hμ : μ.len ≤ n) :
    (∏ i, (1 + (kβ (n := n)) * kx i)) * GPt (kβ (n := n)) kx (kb (n := n)) μ.parts =
      (∏ i ∈ range μ.len, (1 + (kβ (n := n)) * kb (μ.part i + 1)))⁻¹ *
        ∑ A ∈ (addRows n μ.parts).powerset,
          (kβ (n := n)) ^ A.card * GPt (kβ (n := n)) kx (kb (n := n)) (addBoxes μ.parts A) := by
  apply kchev_field_q _ _ _ _ (by simp [kb]) _ _ _ μ hμ
  · intro h
    have h1 : (MvPolynomial.X (Sum.inr (Sum.inr ())) : MvPolynomial (KVar n) ℚ) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n)
      rw [map_zero]; exact h
    exact MvPolynomial.X_ne_zero _ h1
  · intro i j hij
    have h1 := IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n) hij
    have h2 := MvPolynomial.X_injective h1
    exact Sum.inl_injective h2
  · intro i
    exact kpoly2_ne_q (n := n) (Sum.inr (Sum.inr ())) (Sum.inl i)
  · intro k
    by_cases hk : k ≤ 1
    · simp [kb, hk]
    · have := kpoly_ne_q (n := n) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl k))
      simpa [kβ, kb, hk, map_add, map_mul] using this

/-- **Lemma (Kchev).** `K`-Chevalley rule (known: BCMP, Sugimoto; direct proof in the note). -/
theorem lem_Kchev (μ : SP) (hμ : μ.len ≤ n) :
    (∏ i, (1 + (kβ (n := n)) * kx i)) * GPt (kβ (n := n)) kx (kb (n := n)) μ.parts =
      (∏ i ∈ range μ.len, (1 + (kβ (n := n)) * kb (μ.part i + 1)))⁻¹ *
        ∑ A ∈ (addRows n μ.parts).powerset, (kβ (n := n)) ^ A.card * GPt (kβ (n := n)) kx (kb (n := n)) (addBoxes μ.parts A) :=
  lem_Kchev_q μ hμ

theorem point_iii_q (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - qq ^ (la.size - μ.size)) * Fpt la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * Fpt la (addBoxes μ.parts A) := by
  have K := kchev_field_q (-1 : RatFunc ℚ) (xq la) bq (by norm_num) (by simp [bq]) (xq_inj_q la)
    (fun i h => by
      have h1 : qq ^ la.part i = -1 := by unfold xq at h; linear_combination h
      have h2 : qq ^ (2 * la.part i) = 1 := by rw [mul_comm, pow_mul, h1]; norm_num
      exact qpow_ne_one_q (by have := part_pos_q la i.isLt; omega) h2)
    (fun k => by
      rcases k with _ | k
      · simp [bq]
      · rw [one_sub_bq_q]; exact inv_ne_zero (pow_ne_zero _ qq_ne_zero_q)) μ h.1
  have hL : ∏ i, (1 + -1 * xq la i) = qq ^ la.size := by
    rw [size_eq_range_q la la.len le_rfl, Finset.sum_range, ← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by unfold xq; ring
  have hM : (∏ i ∈ range μ.len, (1 + -1 * bq (μ.part i + 1)))⁻¹ = qq ^ μ.size := by
    rw [size_eq_range_q μ μ.len le_rfl, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [one_sub_bq_q, inv_inv]
  rw [hL, hM] at K
  -- restrict the sum to subsets of the minimal rows
  have hsub := minRows_sub_addRows_q la μ h
  have hres : ∑ A ∈ (addRows la.len μ.parts).powerset,
        (-1 : RatFunc ℚ) ^ A.card * GPt (-1) (xq la) bq (addBoxes μ.parts A) =
      ∑ A ∈ (minRows la μ.parts).powerset, (-1 : RatFunc ℚ) ^ A.card * Fpt la (addBoxes μ.parts A) := by
    symm
    apply sum_subset (powerset_mono.mpr hsub)
    intro A hA hnot
    rw [mem_powerset] at hA hnot
    obtain ⟨i, hiA, hi⟩ := not_subset.mp hnot
    obtain ⟨ν, hν, hνlen⟩ := addBoxes_sp'_q la.len μ h.1 A hA
    have hz : Fpt la ν.parts = 0 := by
      apply point_i_q la ν hνlen
      intro hsubν
      apply hi
      have h1 := hsubν.2 i
      have hsp := addRows_spec_q la.len μ.parts (hA hiA)
      simp only [SP.part, hν] at h1
      rw [getD_addBoxes_q μ.parts A (hA.trans (filter_subset _ _)), if_pos hiA] at h1
      have hiR := hA hiA
      simp only [addRows, mem_filter, mem_range] at hiR
      simp only [minRows, mem_filter, mem_range]
      exact ⟨hiR.1, hiR.2.1, h1⟩
    rw [← hν]
    show _ * Fpt la ν.parts = 0
    rw [hz, mul_zero]
  rw [hres, ← Finset.sum_filter_add_sum_filter_not _ (·.Nonempty)] at K
  have hE : (minRows la μ.parts).powerset.filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact empty_subset _, h⟩⟩
  rw [hE, sum_singleton, card_empty, pow_zero, one_mul, addBoxes_empty_q] at K
  have hsum : ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : RatFunc ℚ) ^ (A.card - 1) * Fpt la (addBoxes μ.parts A) =
      - ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : RatFunc ℚ) ^ A.card * Fpt la (addBoxes μ.parts A) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by have := ht.2.card_pos; omega⟩
    rw [hm]; simp [pow_succ]
  rw [hsum]
  have hq : qq ^ la.size = qq ^ (la.size - μ.size) * qq ^ μ.size := by
    rw [← pow_add]; congr 1; omega
  have hμ0 : qq ^ μ.size ≠ 0 := pow_ne_zero _ qq_ne_zero_q
  have hF : GPt (-1 : RatFunc ℚ) (xq la) bq μ.parts = Fpt la μ.parts := rfl
  rw [hq, hF, mul_assoc, mul_comm (qq ^ μ.size), ← mul_assoc] at K
  have K2 := mul_right_cancel₀ hμ0 (K.trans (mul_comm _ _))
  linear_combination -K2

theorem lem_point_q (la : SP) :
    (∀ ν : SP, ν.len ≤ la.len → ¬ ν.Subset la → Fpt la ν.parts = 0) ∧ Fpt la [] = 1 ∧
    Fpt la la.parts = FlamFormula la ∧
    (∀ μ : SP, μ.Subset la → μ.size < la.size →
      (1 - qq ^ (la.size - μ.size)) * Fpt la μ.parts =
        ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
          (-1) ^ (A.card - 1) * Fpt la (addBoxes μ.parts A)) :=
  ⟨point_i_q la, point_empty_q la, point_ii_q la, point_iii_q la⟩

/-- **Lemma (point).** -/
theorem lem_point (la : SP) :
    (∀ ν : SP, ν.len ≤ la.len → ¬ ν.Subset la → Fpt la ν.parts = 0) ∧ Fpt la [] = 1 ∧
    Fpt la la.parts = FlamFormula la ∧
    (∀ μ : SP, μ.Subset la → μ.size < la.size →
      (1 - qq ^ (la.size - μ.size)) * Fpt la μ.parts =
        ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
          (-1) ^ (A.card - 1) * Fpt la (addBoxes μ.parts A)) :=
  lem_point_q la

/-! ### Lemma (GBvalue) -/

/-! ### [IN13, Def. 2.1] and the injective-map form `GPt` -/

section GPsymDef
variable {K : Type*} [Field K] {n : ℕ}

/-- **[IN13, Def. 2.1]**, as written there:
  `GP_κ(x_1, …, x_n | b) = 1/(n-r)! ∑_{w ∈ S_n} w(∏_{i ≤ r} [x_i|b]^{κ_i}
  ∏_{i ≤ r, i < j ≤ n} (x_i ⊕ x_j)/(x_i ⊖ x_j))`, `r = ℓ(κ)`. -/
noncomputable def GPsym (β : K) (x : Fin n → K) (b : ℕ → K) (κ : List ℕ) : K :=
  ((n - κ.length).factorial : K)⁻¹ *
    ∑ w : Equiv.Perm (Fin n),
      (∏ i : Fin n, if h : i.val < κ.length then facK β (x (w i)) b (κ.get ⟨i, h⟩) else 1) *
        ∏ i : Fin n, ∏ j : Fin n,
          if i.val < κ.length ∧ i < j then piK β (x (w i)) (x (w j)) else 1

end GPsymDef

/-- Restriction of a permutation of `Fin n` to the first `r` points, as an injective map. -/
def permRestrict {r n : ℕ} (h : r ≤ n) (w : Equiv.Perm (Fin n)) : Fin r ↪ Fin n :=
  ⟨fun i => w (Fin.castLE h i), w.injective.comp (Fin.castLE_injective h)⟩

theorem permRestrict_apply_q {r n : ℕ} (h : r ≤ n) (w : Equiv.Perm (Fin n)) (i : Fin r) :
    permRestrict h w i = w (Fin.castLE h i) := rfl

open Classical in
/-- Every injective map `Fin r → Fin n` is the restriction of exactly `(n - r)!` permutations. -/
theorem card_permRestrict_fiber_q {r n : ℕ} (h : r ≤ n) (a : Fin r ↪ Fin n) :
    Fintype.card {w : Equiv.Perm (Fin n) // permRestrict h w = a} = (n - r).factorial := by
  -- every injective map extends to a permutation
  have hext : ∀ a : Fin r ↪ Fin n, ∃ w : Equiv.Perm (Fin n), permRestrict h w = a := by
    intro a
    let e : {y : Fin n // y ∈ Set.range (Fin.castLE h)} ≃ {y : Fin n // y ∈ Set.range a} :=
      (Equiv.ofInjective _ (Fin.castLE_injective h)).symm.trans (Equiv.ofInjective _ a.injective)
    refine ⟨e.extendSubtype, ?_⟩
    ext i
    rw [permRestrict_apply_q, Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
    simp [e]
  -- all fibres have the same size
  have hsame : ∀ a : Fin r ↪ Fin n,
      Fintype.card {w : Equiv.Perm (Fin n) // permRestrict h w = a} =
        Fintype.card {w : Equiv.Perm (Fin n) // permRestrict h w = permRestrict h 1} := by
    intro a
    obtain ⟨w₀, hw₀⟩ := hext a
    refine (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft w₀) fun s => ?_)).symm
    subst hw₀
    constructor
    · intro hs
      ext i
      have := DFunLike.congr_fun hs i
      simp only [permRestrict_apply_q, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply] at this ⊢
      rw [this]
    · intro hs
      ext i
      have := DFunLike.congr_fun hs i
      simp only [permRestrict_apply_q, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply] at this ⊢
      exact congrArg Fin.val (w₀.injective this)
  have hsum : ∑ a : Fin r ↪ Fin n,
      Fintype.card {w : Equiv.Perm (Fin n) // permRestrict h w = a} = n.factorial := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (permRestrict h)),
      Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun a _ => hsame a), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    ← Nat.factorial_mul_descFactorial h, mul_comm] at hsum
  rw [hsame a]
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 => ?_) hsum
  rw [Nat.descFactorial_eq_zero_iff_lt] at h0
  omega

open Classical in
/-- A sum over `S_n` of a function of the restriction to `Fin r` counts every injective map
  `(n - r)!` times. -/
theorem sum_permRestrict_q {M : Type*} [AddCommMonoid M] {r n : ℕ} (h : r ≤ n)
    (F : (Fin r ↪ Fin n) → M) :
    ∑ w : Equiv.Perm (Fin n), F (permRestrict h w) = (n - r).factorial • ∑ a, F a := by
  rw [← Fintype.sum_fiberwise (permRestrict h) (fun w => F (permRestrict h w)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hF : ∀ w : {w : Equiv.Perm (Fin n) // permRestrict h w = a},
      F (permRestrict h w.1) = F a := fun w => by rw [w.2]
  simp only [hF, Finset.sum_const, Finset.card_univ, card_permRestrict_fiber_q h a]

/-- **[IN13, Def. 2.1] in the injective-map form.** The sum over `w ∈ S_n` takes every injective
  map `a = w|_{[r]}` exactly `(n - r)!` times, because the term of `w` depends only on `a`
  (the unused variables enter through `∏_{j ∉ a} π(x_{a_i}, x_j)`). Needs `(n - r)! ≠ 0`. -/
theorem GPsym_eq_GPt_q {K : Type*} [Field K] [CharZero K] {n : ℕ} (β : K) (x : Fin n → K)
    (b : ℕ → K) (κ : List ℕ) (hκ : κ.length ≤ n) : GPsym β x b κ = GPt β x b κ := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : (Fin κ.length ↪ Fin n) → K, ∀ a, G a =
      (∏ i, facK β (x (a i)) b (κ.get i)) *
        (∏ i, ∏ i', if i < i' then piK β (x (a i)) (x (a i')) else 1) *
        ∏ i, ∏ j, if j ∈ Set.range a then 1 else piK β (x (a i)) (x j) := ⟨_, fun _ => rfl⟩
  have hterm : ∀ w : Equiv.Perm (Fin n),
      (∏ i : Fin n, if h : i.val < κ.length then facK β (x (w i)) b (κ.get ⟨i, h⟩) else 1) *
        (∏ i : Fin n, ∏ j : Fin n,
          if i.val < κ.length ∧ i < j then piK β (x (w i)) (x (w j)) else 1) =
      G (permRestrict hκ w) := by
    intro w
    set a := permRestrict hκ w with ha
    have hmem : ∀ j : Fin n, w j ∈ Set.range a ↔ j.val < κ.length := by
      intro j
      constructor
      · rintro ⟨i, hi⟩
        have := w.injective hi
        rw [← this]
        exact i.isLt
      · intro hj
        exact ⟨⟨j.val, hj⟩, rfl⟩
    rw [hG, mul_assoc]
    congr 1
    · exact (Fintype.prod_of_injective (Fin.castLE hκ) (Fin.castLE_injective hκ)
        (fun i : Fin κ.length => facK β (x (a i)) b (κ.get i))
        (fun i : Fin n =>
          if h : i.val < κ.length then facK β (x (w i)) b (κ.get ⟨i, h⟩) else 1)
        (fun i hi => dite_eq_right fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩)
        (fun i => by
          rw [dite_eq_left (show (Fin.castLE hκ i).val < κ.length from i.isLt)]
          rfl)).symm
    · rw [← Finset.prod_mul_distrib]
      refine (Fintype.prod_of_injective (Fin.castLE hκ) (Fin.castLE_injective hκ)
        (fun i₀ : Fin κ.length =>
          (∏ i', if i₀ < i' then piK β (x (a i₀)) (x (a i')) else 1) *
            ∏ j, if j ∈ Set.range a then 1 else piK β (x (a i₀)) (x j))
        (fun i : Fin n => ∏ j : Fin n,
          if i.val < κ.length ∧ i < j then piK β (x (w i)) (x (w j)) else 1)
        (fun i hi => Finset.prod_eq_one fun j _ =>
          ite_eq_right fun hc => hi ⟨⟨i.val, hc.1⟩, rfl⟩) fun i₀ => ?_).symm
      have hpt : ∀ j : Fin n,
          (if (Fin.castLE hκ i₀).val < κ.length ∧ Fin.castLE hκ i₀ < j then
              piK β (x (w (Fin.castLE hκ i₀))) (x (w j)) else 1) =
            (if hj : j.val < κ.length then
                (if i₀ < (⟨j.val, hj⟩ : Fin κ.length) then
                  piK β (x (a i₀)) (x (a ⟨j.val, hj⟩)) else 1)
              else 1) *
            (if w j ∈ Set.range a then 1 else piK β (x (a i₀)) (x (w j))) := by
        intro j
        by_cases hj : j.val < κ.length
        · rw [dite_eq_left hj, ite_eq_left ((hmem j).mpr hj), mul_one]
          by_cases hc : i₀ < (⟨j.val, hj⟩ : Fin κ.length)
          · rw [ite_eq_left hc, ite_eq_left ⟨i₀.isLt, hc⟩]
            rfl
          · rw [ite_eq_right hc, ite_eq_right fun h => hc h.2]
        · rw [dite_eq_right hj, ite_eq_right (fun h => hj ((hmem j).mp h)), one_mul,
            ite_eq_left ⟨i₀.isLt, Fin.lt_def.mpr (lt_of_lt_of_le i₀.isLt (not_lt.mp hj))⟩]
          rfl
      rw [Finset.prod_congr rfl (fun j _ => hpt j), Finset.prod_mul_distrib]
      congr 1
      · exact Fintype.prod_of_injective (Fin.castLE hκ) (Fin.castLE_injective hκ)
          (fun i' : Fin κ.length => if i₀ < i' then piK β (x (a i₀)) (x (a i')) else 1)
          (fun j : Fin n => if hj : j.val < κ.length then
              (if i₀ < (⟨j.val, hj⟩ : Fin κ.length) then
                piK β (x (a i₀)) (x (a ⟨j.val, hj⟩)) else 1)
            else 1)
          (fun j hj => dite_eq_right fun hlt => hj ⟨⟨j.val, hlt⟩, rfl⟩)
          (fun i' => by
            rw [dite_eq_left (show (Fin.castLE hκ i').val < κ.length from i'.isLt)]
            rfl)
      · exact (Equiv.prod_comp w
          (fun j' => if j' ∈ Set.range a then 1 else piK β (x (a i₀)) (x j'))).symm
  calc GPsym β x b κ
      = ((n - κ.length).factorial : K)⁻¹ * ∑ w : Equiv.Perm (Fin n), G (permRestrict hκ w) := by
        unfold GPsym
        congr 1
        exact Finset.sum_congr rfl fun w _ => hterm w
    _ = ((n - κ.length).factorial : K)⁻¹ * ((n - κ.length).factorial • ∑ a, G a) := by
        rw [sum_permRestrict_q hκ G]
    _ = ∑ a, G a := by
        rw [nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
    _ = GPt β x b κ := by
        unfold GPt
        exact Finset.sum_congr rfl fun a _ => hG a

/-! ### Specialization of an identity of rational functions to a point -/

section SpecRing
variable {R R' : Type*} [CommRing R] [CommRing R']

/-- `x ⊖ y = (x - y)/(1 + β y)` in a commutative ring in which `1 + β y` is invertible. -/
noncomputable def ominusR (β x y : R) : R := (x - y) * Ring.inverse (1 + β * y)

/-- `π(x, y) = (x ⊕ y)/(x ⊖ y) = (x ⊕ y)(1 + β y)/(x - y)` in a commutative ring in which
  `x - y` is invertible. -/
noncomputable def piR (β x y : R) : R :=
  (x + y + β * x * y) * (1 + β * y) * Ring.inverse (x - y)

/-- The right side of [IN13, Def. 2.1] in a commutative ring (`GPsym` without a field). -/
noncomputable def GPsymR {n : ℕ} (β : R) (x : Fin n → R) (b : ℕ → R) (κ : List ℕ) : R :=
  Ring.inverse (((n - κ.length).factorial : ℕ) : R) *
    ∑ w : Equiv.Perm (Fin n),
      (∏ i : Fin n, if h : i.val < κ.length then
          ∏ m ∈ range (κ.get ⟨i, h⟩), (x (w i) + b (m + 1) + β * x (w i) * b (m + 1)) else 1) *
        ∏ i : Fin n, ∏ j : Fin n,
          if i.val < κ.length ∧ i < j then piR β (x (w i)) (x (w j)) else 1

open Classical in
/-- The right side of [IN13, (9.2)] in a commutative ring. -/
noncomputable def svSumR {n ℓ : ℕ} (μf : Fin ℓ → ℕ) (β : R) (x : Fin n → R) (b : ℕ → R) : R :=
  ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := μf)),
    ∏ u, β ^ ((S u).card - 1) * ∏ y ∈ S u,
      (if y.2 then ominusR β (x y.1) (b (content u + 1))
        else x y.1 + b (content u + 1) + β * x y.1 * b (content u + 1))

theorem map_ominusR_q (f : R →+* R') {β x y : R} (h : IsUnit (1 + β * y)) :
    f (ominusR β x y) = ominusR (f β) (f x) (f y) := by
  unfold ominusR
  rw [map_mul, h.map_ringInverse f]
  simp only [map_sub, map_add, map_mul, map_one]

theorem map_piR_q (f : R →+* R') {β x y : R} (h : IsUnit (x - y)) :
    f (piR β x y) = piR (f β) (f x) (f y) := by
  unfold piR
  rw [map_mul, h.map_ringInverse f]
  simp only [map_sub, map_add, map_mul, map_one]

theorem map_GPsymR_q (f : R →+* R') {n : ℕ} (β : R) (x : Fin n → R) (b : ℕ → R) (κ : List ℕ)
    (hfac : IsUnit (((n - κ.length).factorial : ℕ) : R))
    (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    f (GPsymR β x b κ) = GPsymR (f β) (fun i => f (x i)) (fun k => f (b k)) κ := by
  unfold GPsymR
  rw [map_mul, hfac.map_ringInverse f, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [map_prod, map_add, map_mul]
    · exact map_one f
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · exact map_piR_q f (hx _ _ fun e => (ne_of_lt h.2) (w.injective e))
    · exact map_one f

open Classical in
theorem map_svSumR_q (f : R →+* R') {n ℓ : ℕ} (μf : Fin ℓ → ℕ) (β : R) (x : Fin n → R)
    (b : ℕ → R) (hb : ∀ c, IsUnit (1 + β * b (c + 1))) :
    f (svSumR μf β x b) = svSumR μf (f β) (fun i => f (x i)) (fun k => f (b k)) := by
  unfold svSumR
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_mul, map_pow, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  split_ifs with h
  · exact map_ominusR_q f (hb _)
  · simp only [map_add, map_mul]

end SpecRing

section SpecField
variable {K : Type*} [Field K]

theorem ominusR_eq_q (β x y : K) : ominusR β x y = ominusK β x y := by
  unfold ominusR ominusK
  rw [Ring.inverse_eq_inv', div_eq_mul_inv]

theorem piR_eq_q (β x y : K) : piR β x y = piK β x y := by
  unfold piR piK oplusK ominusK
  rw [Ring.inverse_eq_inv', div_div_eq_mul_div, div_eq_mul_inv]

theorem GPsymR_eq_q {n : ℕ} (β : K) (x : Fin n → K) (b : ℕ → K) (κ : List ℕ) :
    GPsymR β x b κ = GPsym β x b κ := by
  unfold GPsymR GPsym facK oplusK
  simp only [piR_eq_q, Ring.inverse_eq_inv']

open Classical in
theorem svSumR_eq_q {n ℓ : ℕ} (μf : Fin ℓ → ℕ) (β : K) (x : Fin n → K) (b : ℕ → K) :
    svSumR μf β x b =
      ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := μf)),
        ∏ u, β ^ ((S u).card - 1) * ∏ y ∈ S u,
          (if y.2 then ominusK β (x y.1) (b (content u + 1))
            else oplusK β (x y.1) (b (content u + 1))) := by
  unfold svSumR oplusK
  simp only [ominusR_eq_q]

/-- Evaluation `ℚ[x_1, …, x_n, b_2, b_3, …, β] → K` at a point of a field of characteristic `0`. -/
noncomputable def kEval [CharZero K] {n : ℕ} (β : K) (x : Fin n → K) (b : ℕ → K) :
    MvPolynomial (KVar n) ℚ →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (Sum.elim x (Sum.elim b fun _ => β))

end SpecField

open Classical in
/-- 📚 **Cited: Ikeda–Naruse [IN13, Thm 9.1, type B, (9.2)]**, in the form of the source
  (T. Ikeda, H. Naruse, *K-theoretic analogues of factorial Schur P- and Q-functions*,
  Adv. Math. 243 (2013), 22–66; arXiv:1112.5223; statement checked against §§2.1, 6.1, 9.1):
  `GB^{(n)}_μ(x|b) = ∑_{T ∈ 𝒯''(μ)} β^{|T|-|μ|} ∏_{(i,j), a ∈ T(i,j)} w_I(i,j;a)`,
  an identity in `ℚ(β, x_1, …, x_n, b_1, b_2, …)`, where
  * `GB^{(n)}_μ(x|b) := GP_μ(x_1, …, x_n | 0, b_1, b_2, …)` [IN13, (6.1)], and `GP_μ` is the
    symmetrized expression `GPsym` of [IN13, Def. 2.1];
  * `𝒯''(μ)` (`IsSetValued`) are the set-valued shifted tableaux with unprimed diagonal;
  * `w_I(i,j;a) = x_a ⊕ b_{j-i}`, `w_I(i,j;a') = x_a ⊖ b_{j-i}`, `b_0 = 0`.
  Here `kb (c + 1)` is `b_c` (and `kb 1 = 0`), so `kb` is the sequence `(0, b_1, b_2, …)`. -/
theorem in13_thm91_cited (n : ℕ) (μ : SP) (hμ : μ.len ≤ n) :
    GPsym (kβ (n := n)) kx (kb (n := n)) μ.parts =
      ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := fun i => μ.parts.get i)),
        ∏ u, (kβ (n := n)) ^ ((S u).card - 1) * ∏ y ∈ S u,
          (if y.2 then ominusK (kβ (n := n)) (kx y.1) (kb (n := n) (content u + 1))
            else oplusK (kβ (n := n)) (kx y.1) (kb (n := n) (content u + 1))) := by
  sorry

open Classical in
/-- **[IN13, Thm 9.1, type B] at a point, in the injective-map form.** Derived from the cited
  identity of rational functions `in13_thm91_cited`:
  * both sides are images of elements of the localization of `ℚ[x, b, β]` at the kernel of the
    evaluation at the point; the only denominators are `(n - r)!`, `x_i - x_j` and
    `1 + β b_c`, which do not vanish at the point; the localization embeds in the field of
    rational functions, so the identity holds there and can be evaluated;
  * `GPsym = GPt` by `GPsym_eq_GPt_q`. -/
theorem in13_thm91_point_q {K : Type*} [Field K] [CharZero K] {n : ℕ} (β : K) (x : Fin n → K)
    (b : ℕ → K) (hb : b 1 = 0) (hx : Function.Injective x) (hβb : ∀ k, 1 + β * b k ≠ 0)
    (μ : SP) (hμ : μ.len ≤ n) :
    GPt β x b μ.parts =
      ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := fun i => μ.parts.get i)),
        ∏ u, β ^ ((S u).card - 1) * ∏ y ∈ S u,
          (if y.2 then ominusK β (x y.1) (b (content u + 1))
            else oplusK β (x y.1) (b (content u + 1))) := by
  -- only `b 1, b 2, …` matter; replace `b` by the sequence that `kb` evaluates to
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ → K, ∀ k, b' k = if k ≤ 1 then 0 else b k := ⟨_, fun _ => rfl⟩
  have hbb : ∀ m, b (m + 1) = b' (m + 1) := by
    intro m
    rw [hb']
    rcases m with _ | m
    · simpa using hb
    · rw [ite_eq_right (by omega)]
  have hβb' : ∀ k, 1 + β * b' k ≠ 0 := by
    intro k
    rw [hb']
    split_ifs
    · simp
    · exact hβb k
  -- the localization of `ℚ[x, b, β]` at the kernel of the evaluation
  set ev := kEval β x b with hev
  have hP : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hM : ∀ y : (RingHom.ker ev).primeCompl, IsUnit (ev y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => y.2 (RingHom.mem_ker.mpr h0)
  have hF : ∀ y : (RingHom.ker ev).primeCompl,
      IsUnit (algebraMap (MvPolynomial (KVar n) ℚ) (KField n) y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => y.2 (by
      have h1 : (y : MvPolynomial (KVar n) ℚ) = 0 :=
        IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n) (by rw [h0, map_zero])
      rw [h1]
      exact Ideal.zero_mem _)
  set ψ : Localization.AtPrime (RingHom.ker ev) →+* K := IsLocalization.lift hM with hψ
  set φ : Localization.AtPrime (RingHom.ker ev) →+* KField n := IsLocalization.lift hF with hφ
  have hφinj : Function.Injective φ := by
    rw [hφ, IsLocalization.lift_injective_iff]
    intro p q
    constructor
    · intro h
      have hinjL : Function.Injective (algebraMap (MvPolynomial (KVar n) ℚ)
          (Localization.AtPrime (RingHom.ker ev))) :=
        IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker ev))
      rw [hinjL h]
    · intro h
      rw [IsFractionRing.injective (MvPolynomial (KVar n) ℚ) (KField n) h]
  -- the coordinates in the localization
  set βL : Localization.AtPrime (RingHom.ker ev) :=
    algebraMap _ _ (MvPolynomial.X (Sum.inr (Sum.inr ())) : MvPolynomial (KVar n) ℚ) with hβL
  set xL : Fin n → Localization.AtPrime (RingHom.ker ev) := fun i =>
    algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (KVar n) ℚ) with hxL
  set bL : ℕ → Localization.AtPrime (RingHom.ker ev) := fun k =>
    algebraMap _ _ (if k ≤ 1 then 0
      else MvPolynomial.X (Sum.inr (Sum.inl k)) : MvPolynomial (KVar n) ℚ) with hbL
  have hφβ : φ βL = kβ := by rw [hφ, hβL, IsLocalization.lift_eq]; rfl
  have hφx : ∀ i, φ (xL i) = kx i := fun i => by rw [hφ, hxL, IsLocalization.lift_eq]; rfl
  have hφb : ∀ k, φ (bL k) = kb k := fun k => by
    rw [hφ, hbL, IsLocalization.lift_eq]
    unfold kb
    split_ifs
    · exact map_zero _
    · rfl
  have hψβ : ψ βL = β := by
    rw [hψ, hβL, IsLocalization.lift_eq, hev]
    simp [kEval]
  have hψx : ∀ i, ψ (xL i) = x i := fun i => by
    rw [hψ, hxL, IsLocalization.lift_eq, hev]
    simp [kEval]
  have hψb : ∀ k, ψ (bL k) = b' k := fun k => by
    rw [hψ, hbL, IsLocalization.lift_eq, hev, hb']
    split_ifs
    · exact map_zero _
    · simp [kEval]
  -- the denominators are units in the localization
  have hunit : ∀ p : MvPolynomial (KVar n) ℚ, ev p ≠ 0 →
      IsUnit (algebraMap _ (Localization.AtPrime (RingHom.ker ev)) p) := fun p hp =>
    IsLocalization.map_units (Localization.AtPrime (RingHom.ker ev))
      (⟨p, fun hmem => hp (RingHom.mem_ker.mp hmem)⟩ : (RingHom.ker ev).primeCompl)
  have hux : ∀ i j, i ≠ j → IsUnit (xL i - xL j) := fun i j hij => by
    have h := hunit (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inl j)) (by
      rw [hev]
      simp only [kEval, map_sub, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      exact sub_ne_zero.mpr fun e => hij (hx e))
    rwa [map_sub] at h
  have hub : ∀ c, IsUnit (1 + βL * bL (c + 1)) := fun c => by
    have h := hunit (1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
        (if c + 1 ≤ 1 then 0 else MvPolynomial.X (Sum.inr (Sum.inl (c + 1))))) (by
      have h1 := hβb' (c + 1)
      rw [← hψb, ← hψβ] at h1
      rw [hψ, hβL, hbL, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      rwa [map_add, map_mul, map_one])
    rwa [map_add, map_mul, map_one] at h
  have hufac : IsUnit ((((n - μ.parts.length).factorial : ℕ) :
      Localization.AtPrime (RingHom.ker ev))) := by
    have h := hunit (((n - μ.parts.length).factorial : ℕ) : MvPolynomial (KVar n) ℚ) (by
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rwa [map_natCast] at h
  -- the identity in the localization, and its value at the point
  have hL : GPsymR βL xL bL μ.parts = svSumR (fun i => μ.parts.get i) βL xL bL := by
    apply hφinj
    rw [map_GPsymR_q φ βL xL bL μ.parts hufac hux, map_svSumR_q φ _ βL xL bL hub]
    simp only [hφβ, hφx, hφb]
    rw [GPsymR_eq_q, svSumR_eq_q]
    exact in13_thm91_cited n μ hμ
  have hK := congrArg ψ hL
  rw [map_GPsymR_q ψ βL xL bL μ.parts hufac hux, map_svSumR_q ψ _ βL xL bL hub] at hK
  simp only [hψβ, hψx, hψb] at hK
  rw [GPsymR_eq_q, svSumR_eq_q, GPsym_eq_GPt_q β x _ μ.parts hμ] at hK
  have e1 : GPt β x b μ.parts = GPt β x b' μ.parts := by
    unfold GPt facK
    simp only [hbb]
  rw [e1]
  simp only [hbb]
  exact hK

open Classical in
/-- Lemma (collapse), the identity, on a shifted shape `μ` (the paper's setting). -/
theorem collapse_strict_q {R : Type*} [CommRing R] (n : ℕ) (μ : SP)
    (ω : Cell μ.parts.length (fun i => μ.parts.get i) → Fin n × Bool → R) :
    ∑ S ∈ univ.filter (IsSetValued (n := n) (μf := fun i => μ.parts.get i)),
        ∏ u, (-1) ^ ((S u).card - 1) * ∏ x ∈ S u, ω u x =
      ∑ T' ∈ SP.MSTPL n μ.parts,
        ∏ u, (ω u (T' u) * ∏ x ∈ (ISet T' u).filter (fun x => lcode x < lcode (T' u)),
          (1 - ω u x)) := by
  refine collapse_shifted_q (fun i i' h => ?_) ω
  have g := gap_q μ 1 i.val (by have := i'.isLt; simp only [SP.len]; omega)
  show μ.parts.get i' + 1 ≤ μ.parts.get i
  rw [get_eq_part_q, get_eq_part_q, ← h]; exact g

/-- `GPt` is symmetric in `x`. -/
theorem GPt_perm_q {K : Type*} [Field K] {n : ℕ} (β : K) (x : Fin n → K) (b : ℕ → K)
    (κ : List ℕ) (σ : Equiv.Perm (Fin n)) : GPt β (x ∘ σ) b κ = GPt β x b κ := by
  unfold GPt
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ) _ _ fun a => ?_
  have happ : ∀ i, (Equiv.embeddingCongr (Equiv.refl _) σ a) i = σ (a i) := fun i => rfl
  simp only [happ, Function.comp]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp σ (fun j' => if j' ∈ Set.range (Equiv.embeddingCongr (Equiv.refl _) σ a)
    then (1 : K) else piK β (x (σ (a i))) (x j'))]
  refine prod_congr rfl fun j _ => ?_
  have hiff : σ j ∈ Set.range (Equiv.embeddingCongr (Equiv.refl _) σ a) ↔ j ∈ Set.range a := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, σ.injective (by rw [← hk, happ])⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [happ, hk]⟩
  by_cases hj : j ∈ Set.range a
  · rw [if_pos hj, if_pos (hiff.mpr hj)]
  · rw [if_neg hj, if_neg (fun h => hj (hiff.mp h))]

theorem prod_zpow_q {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, qq ^ f i = qq ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ qq_ne_zero_q]

theorem lem_GBvalue_q (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, qq ^ pq la T * ∏ u, (1 - qq ^ wq la u (T u)) =
      Fpt la μ.parts := by
  classical
  -- reversed variables `x_k = 1 - q^{λ_{n+1-k}}`
  have hrev : (fun k : Fin la.len => (1 : RatFunc ℚ) - qq ^ Lof la (k, false)) =
      xq la ∘ Fin.revPerm := by
    funext k
    simp only [Function.comp, Fin.revPerm_apply, xq, Lof, SP.toStrictPart, Fin.val_rev]
    congr 2
  have hω : ∀ (u : Cell μ.parts.length (fun i => μ.parts.get i)) (y : Fin la.len × Bool),
      (if y.2 then ominusK (-1 : RatFunc ℚ) (1 - qq ^ Lof la (y.1, false)) (bq (content u + 1))
        else oplusK (-1 : RatFunc ℚ) (1 - qq ^ Lof la (y.1, false)) (bq (content u + 1))) =
      1 - qq ^ wq la u y := by
    intro u y
    have hc : qq ^ content u ≠ 0 := pow_ne_zero _ qq_ne_zero_q
    have hL : Lof la y = Lof la (y.1, false) := rfl
    unfold wq
    cases hy : y.2
    · simp only [Bool.false_eq_true, if_false]
      rw [oplus_q, zpow_sub₀ qq_ne_zero_q, zpow_natCast, zpow_natCast, hL, div_eq_mul_inv]
    · simp only [if_true]
      unfold ominusK
      rw [one_sub_bq_q, zpow_add₀ qq_ne_zero_q, zpow_natCast, zpow_natCast, hL]
      have hb : bq (content u + 1) = 1 - (qq ^ content u)⁻¹ := by
        have := one_sub_bq_q (content u); linear_combination -this
      rw [hb, div_eq_iff (inv_ne_zero hc)]
      field_simp
      ring
  have hIN := in13_thm91_point_q (-1 : RatFunc ℚ)
    (fun k : Fin la.len => (1 : RatFunc ℚ) - qq ^ Lof la (k, false)) bq (by simp [bq])
    (by rw [hrev]; exact (xq_inj_q la).comp Fin.revPerm.injective)
    (fun k => by
      rcases k with _ | k
      · simp [bq]
      · rw [one_sub_bq_q]; exact inv_ne_zero (pow_ne_zero _ qq_ne_zero_q)) μ h.1
  simp only [hω] at hIN
  rw [hrev, GPt_perm_q] at hIN
  have hC := collapse_strict_q la.len μ (fun u y => (1 : RatFunc ℚ) - qq ^ wq la u y)
  unfold Fpt
  rw [hIN, hC]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib, mul_comm]
  congr 1
  unfold pq
  rw [← prod_zpow_q]
  refine prod_congr rfl fun u _ => ?_
  rw [← prod_zpow_q]
  refine prod_congr rfl fun y _ => by ring

/-- **Lemma (GBvalue).** Proof uses Ikeda–Naruse [IN13, Thm 9.1] (cited in the form of the
  source, `in13_thm91_cited`; evaluated at the point by `in13_thm91_point_q`) and
  `lem_collapse`. -/
theorem lem_GBvalue (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, qq ^ pq la T * ∏ u, (1 - qq ^ wq la u (T u)) = Fpt la μ.parts :=
  lem_GBvalue_q la μ h

/-! ### Lemma (rpprec): cells, minimal cells -/

theorem mem_skew_q (la : SP) (l : List ℕ) (u : ℕ × ℕ) :
    u ∈ skewCellsL la l ↔ u.1 < la.len ∧ u.2 < la.part u.1 ∧ l.getD u.1 0 ≤ u.2 := by
  simp only [skewCellsL, SP.cells, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    have := gap_q la u.1 0 (by omega)
    simp only [Nat.zero_add] at this
    exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩

theorem card_skew_q (la μ : SP) (h : μ.Subset la) :
    (skewCellsL la μ.parts).card = la.size - μ.size := by
  rw [size_eq_range_q μ la.len h.1, size_eq_range_q la la.len le_rfl,
    ← sum_tsub_distrib _ (fun i _ => h.2 i),
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := range la.len)
      (fun u hu => mem_range.mpr ((mem_skew_q la μ.parts u).mp hu).1)]
  refine sum_congr rfl fun i hi => ?_
  have : (skewCellsL la μ.parts).filter (fun u => u.1 = i) =
      (Ico (μ.part i) (la.part i)).image (fun c => (i, c)) := by
    ext u
    simp only [mem_filter, mem_skew_q, mem_image, mem_Ico, SP.part]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, rfl⟩; exact ⟨u.2, ⟨h3, h2⟩, rfl⟩
    · rintro ⟨c, ⟨h3, h2⟩, rfl⟩; exact ⟨⟨mem_range.mp hi, h2, h3⟩, rfl⟩
  rw [this, card_image_of_injective _ (fun a b hab => by simpa using hab), Nat.card_Ico]

theorem minRows_of_q (la μ : SP) {i : ℕ} (h1 : i ≤ μ.len) (h2 : μ.part i + 1 ≤ la.part i)
    (h3 : 0 < i → μ.part i + 1 < μ.part (i - 1)) : i ∈ minRows la μ.parts := by
  simp only [minRows, mem_filter, mem_range]
  refine ⟨by simp only [SP.len] at h1; omega, ?_, h2⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_bump_q _ _ h1, getD_bump_q _ _ h1]
  have hbl : b ≤ μ.len := by
    rw [length_bump_q] at hb; simp only [SP.len] at h1 ⊢; split_ifs at hb <;> omega
  have g := gap_q μ (b - a) a (by omega)
  rw [show a + (b - a) = b by omega] at g
  simp only [SP.part] at g h3
  by_cases hb2 : b = a + 1
  · subst hb2
    by_cases hbi : a + 1 = i
    · subst hbi
      have := h3 (by omega)
      simp only [Nat.add_sub_cancel] at this
      split_ifs <;> omega
    · split_ifs <;> omega
  · split_ifs <;> omega

/-! ### Lemma (rpprec): counting -/

/-- Reverse plane partitions of `λ/l` with sum `k`. -/
abbrev RP (la : SP) (l : List ℕ) (k : ℕ) :=
  {π : skewCellsL la l → Fin (k + 1) // IsRPP la l (fun u => (π u).val) ∧ ∑ u, (π u).val = k}

open Classical in
/-- The coefficient of `q^k` in `rpp_{λ/l}`. -/
noncomputable def rppCount (la : SP) (l : List ℕ) (k : ℕ) : ℕ := Fintype.card (RP la l k)

theorem coeff_rppL_q (la : SP) (l : List ℕ) (k : ℕ) :
    coeff k (rppL la l) = (rppCount la l k : ℚ) := by
  simp only [rppL, coeff_mk, rppCount]

theorem sum_subtype_eq_q (s : Finset (ℕ × ℕ)) (f : s → ℕ) :
    ∑ u, f u = ∑ x ∈ s, if h : x ∈ s then f ⟨x, h⟩ else 0 := by
  rw [← Finset.sum_coe_sort s]
  refine sum_congr rfl fun u _ => ?_
  simp

open Classical in
/-- Reverse plane partitions vanishing outside an up-set are those of the up-set. -/
theorem zero_ext_card_q (la : SP) (l l' : List ℕ) (k : ℕ)
    (hsub : skewCellsL la l' ⊆ skewCellsL la l)
    (hup : ∀ u v : ℕ × ℕ, u ∈ skewCellsL la l' → v ∈ skewCellsL la l →
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 + 1 ∧ v.2 + 1 = u.2) → v ∈ skewCellsL la l') :
    Fintype.card {π : RP la l k //
        ∀ u : skewCellsL la l, u.1 ∉ skewCellsL la l' → (π.1 u).val = 0} = rppCount la l' k := by
  apply Fintype.card_congr
  refine ⟨fun π => ⟨fun u => π.1.1 ⟨u.1, hsub u.2⟩, ⟨?_, ?_⟩, ?_⟩,
    fun π' => ⟨⟨fun u => if h : u.1 ∈ skewCellsL la l' then π'.1 ⟨u.1, h⟩ else 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · intro u v h1 h2; exact π.1.2.1.1 ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ h1 h2
  · intro u v h1 h2; exact π.1.2.1.2 ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ h1 h2
  · have hs := π.1.2.2
    rw [sum_subtype_eq_q] at hs ⊢
    refine Eq.trans ?_ hs
    rw [← sum_subset hsub (fun x hx hx' => by rw [dif_pos hx]; exact π.2 ⟨x, hx⟩ hx')]
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos hx, dif_pos (hsub hx)]
  · intro u v h1 h2
    by_cases hu : u.1 ∈ skewCellsL la l'
    · have hv := hup u.1 v.1 hu v.2 (Or.inl ⟨h1, h2⟩)
      simp only [dif_pos hu, dif_pos hv]
      exact π'.2.1.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ h1 h2
    · simp [dif_neg hu]
  · intro u v h1 h2
    by_cases hu : u.1 ∈ skewCellsL la l'
    · have hv := hup u.1 v.1 hu v.2 (Or.inr ⟨h1, h2⟩)
      simp only [dif_pos hu, dif_pos hv]
      exact π'.2.1.2 ⟨u.1, hu⟩ ⟨v.1, hv⟩ h1 h2
    · simp [dif_neg hu]
  · have hs := π'.2.2
    rw [sum_subtype_eq_q] at hs ⊢
    refine Eq.trans ?_ hs
    rw [← sum_subset hsub (fun x hx hx' => by rw [dif_pos hx]; simp [dif_neg hx'])]
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos (hsub hx), dif_pos hx]; simp [dif_pos hx]
  · intro u hu; simp [dif_neg hu]
  · intro π
    apply Subtype.ext; apply Subtype.ext; funext u
    by_cases hu : u.1 ∈ skewCellsL la l'
    · simp [dif_pos hu]
    · simp only [dif_neg hu]
      exact (Fin.ext (by rw [π.2 u hu]; rfl)).symm
  · intro π'
    apply Subtype.ext; funext u
    simp [dif_pos u.2]

open Classical in
/-- Subtracting `1` from every entry. -/
theorem shift_card_q (la : SP) (l : List ℕ) (k N : ℕ) (hN : (skewCellsL la l).card = N) :
    Fintype.card {π : RP la l k // ∀ u, 1 ≤ (π.1 u).val} =
      if N ≤ k then rppCount la l (k - N) else 0 := by
  have hcard : (univ : Finset (skewCellsL la l)).card = N := by rw [card_univ, Fintype.card_coe, hN]
  have hsum : ∀ π : RP la l k, (∀ u, 1 ≤ (π.1 u).val) →
      ∑ u, ((π.1 u).val - 1) + N = k := by
    intro π hπ
    rw [← hcard, card_eq_sum_ones, ← sum_add_distrib]
    exact (sum_congr rfl fun u _ => Nat.sub_add_cancel (hπ u)).trans π.2.2
  split_ifs with hk
  · apply Fintype.card_congr
    refine ⟨fun π => ⟨fun u => ⟨(π.1.1 u).val - 1, ?_⟩, ⟨?_, ?_⟩, ?_⟩,
      fun π' => ⟨⟨fun u => ⟨(π'.1 u).val + 1, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · have h1 := hsum π.1 π.2
      have h2 : (π.1.1 u).val - 1 ≤ ∑ v, ((π.1.1 v).val - 1) :=
        single_le_sum (f := fun v => (π.1.1 v).val - 1) (fun _ _ => Nat.zero_le _) (mem_univ u)
      omega
    · intro u v h1 h2
      have h : (π.1.1 u).val ≤ (π.1.1 v).val := π.1.2.1.1 u v h1 h2
      show (π.1.1 u).val - 1 ≤ (π.1.1 v).val - 1; omega
    · intro u v h1 h2
      have h : (π.1.1 u).val ≤ (π.1.1 v).val := π.1.2.1.2 u v h1 h2
      show (π.1.1 u).val - 1 ≤ (π.1.1 v).val - 1; omega
    · have h1 := hsum π.1 π.2; simp only; omega
    · have h2 : (π'.1 u).val ≤ ∑ v, (π'.1 v).val :=
        single_le_sum (f := fun v => (π'.1 v).val) (fun _ _ => Nat.zero_le _) (mem_univ u)
      have h3 := π'.2.2
      have hpos : 0 < N := by rw [← hN]; exact card_pos.mpr ⟨u.1, u.2⟩
      omega
    · intro u v h1 h2
      have h : (π'.1 u).val ≤ (π'.1 v).val := π'.2.1.1 u v h1 h2
      show (π'.1 u).val + 1 ≤ (π'.1 v).val + 1; omega
    · intro u v h1 h2
      have h : (π'.1 u).val ≤ (π'.1 v).val := π'.2.1.2 u v h1 h2
      show (π'.1 u).val + 1 ≤ (π'.1 v).val + 1; omega
    · simp only [sum_add_distrib, π'.2.2, sum_const, hcard, smul_eq_mul, mul_one]; omega
    · intro u; simp
    · intro π
      apply Subtype.ext; apply Subtype.ext; funext u
      apply Fin.ext; simp only; have := π.2 u; omega
    · intro π'
      apply Subtype.ext; funext u
      apply Fin.ext; simp
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun π => by have := hsum π.1 π.2; omega⟩

/-- No zero at a minimal cell implies no zero at all. -/
theorem min_zero_q (la μ : SP) (k : ℕ) (π : RP la μ.parts k)
    (hmin : ∀ i ∈ minRows la μ.parts,
      ¬ ∀ u : skewCellsL la μ.parts, u.1 = (i, μ.parts.getD i 0) → (π.1 u).val = 0) :
    ∀ u, 1 ≤ (π.1 u).val := by
  have key : ∀ m i c (hu : (i, c) ∈ skewCellsL la μ.parts), 2 * i + c = m →
      1 ≤ (π.1 ⟨(i, c), hu⟩).val := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i c hu hm
      obtain ⟨hi, hc, hμc⟩ := (mem_skew_q la μ.parts (i, c)).mp hu
      simp only at hi hc hμc
      rcases Nat.lt_or_ge (μ.parts.getD i 0) c with hlt | hge
      · have hv : (i, c - 1) ∈ skewCellsL la μ.parts :=
          (mem_skew_q _ _ _).mpr ⟨hi, by simp only; omega, by simp only; omega⟩
        have h1 := ih (2 * i + (c - 1)) (by omega) i (c - 1) hv rfl
        have h2 : (π.1 ⟨(i, c - 1), hv⟩).val ≤ (π.1 ⟨(i, c), hu⟩).val :=
          π.2.1.1 ⟨(i, c - 1), hv⟩ ⟨(i, c), hu⟩ rfl (by simp only; omega)
        omega
      · have hce : c = μ.parts.getD i 0 := by omega
        by_cases hmr : i ∈ minRows la μ.parts
        · have hex := hmin i hmr
          push_neg at hex
          obtain ⟨u, hu1, hu2⟩ := hex
          subst hce
          have hue : u = ⟨(i, μ.parts.getD i 0), hu⟩ := Subtype.ext hu1
          rw [← hue]; omega
        · have hi0 : 0 < i ∧ μ.part (i - 1) ≤ μ.part i + 1 := by
            by_contra hcon
            apply hmr
            by_cases hil : i ≤ μ.len
            · exact minRows_of_q la μ hil (by have : μ.part i = μ.parts.getD i 0 := rfl; omega)
                (fun hp => by by_contra h'; exact hcon ⟨hp, by omega⟩)
            · exfalso; apply hcon
              refine ⟨by omega, ?_⟩
              rw [part_eq_zero_q μ (i := i - 1) (by omega)]; omega
          obtain ⟨hpos, hup⟩ := hi0
          have hg := gap_q la 1 (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at hg
          have hv : (i - 1, c + 1) ∈ skewCellsL la μ.parts :=
            (mem_skew_q _ _ _).mpr ⟨by simp only; omega, by simp only; omega,
              by simp only [SP.part] at hup ⊢; omega⟩
          have h1 := ih (2 * (i - 1) + (c + 1)) (by omega) (i - 1) (c + 1) hv rfl
          have h2 : (π.1 ⟨(i - 1, c + 1), hv⟩).val ≤ (π.1 ⟨(i, c), hu⟩).val :=
            π.2.1.2 ⟨(i - 1, c + 1), hv⟩ ⟨(i, c), hu⟩ (by simp only; omega) (by simp only)
          omega
  intro u; exact key _ u.1.1 u.1.2 u.2 rfl

theorem rpprec_count_q (la μ : SP) (h : μ.Subset la) (k : ℕ) :
    (rppCount la μ.parts k : ℤ) -
        (if la.size - μ.size ≤ k then (rppCount la μ.parts (k - (la.size - μ.size)) : ℤ) else 0) =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * (rppCount la (addBoxes μ.parts A) k : ℤ) := by
  classical
  set S : ℕ → Finset (RP la μ.parts k) := fun i => univ.filter (fun π =>
    ∀ u : skewCellsL la μ.parts, u.1 = (i, μ.parts.getD i 0) → (π.1 u).val = 0) with hS
  have hIE := Finset.inclusion_exclusion_card_inf_compl (minRows la μ.parts) S
  have hL : ((minRows la μ.parts).inf fun i => (S i)ᶜ).card =
      if la.size - μ.size ≤ k then rppCount la μ.parts (k - (la.size - μ.size)) else 0 := by
    rw [← shift_card_q la μ.parts k _ (card_skew_q la μ h), Fintype.card_subtype]
    congr 1; ext π
    simp only [Finset.mem_inf, mem_compl, hS, mem_filter, mem_univ, true_and]
    constructor
    · exact min_zero_q la μ k π
    · intro hall i hi hz
      obtain ⟨_, h2, _⟩ := minRows_spec_q la μ.parts hi
      have hil : i < la.len := by
        by_contra hc; rw [part_eq_zero_q la (by omega)] at h2; omega
      have hu : (i, μ.parts.getD i 0) ∈ skewCellsL la μ.parts :=
        (mem_skew_q _ _ _).mpr ⟨hil, by simp only; omega, le_rfl⟩
      have h3 := hall ⟨_, hu⟩
      have h4 := hz ⟨_, hu⟩ rfl
      omega
  have hR : ∀ t ∈ (minRows la μ.parts).powerset, t.Nonempty →
      (t.inf S).card = rppCount la (addBoxes μ.parts t) k := by
    intro t ht hne
    rw [mem_powerset] at ht
    obtain ⟨ν, hν, hνla, _⟩ := addBoxes_sp_q la μ h t ht hne
    have hD := getD_addBoxes_q μ.parts t (ht.trans (minRows_sub_q la μ.parts))
    have hsub : skewCellsL la (addBoxes μ.parts t) ⊆ skewCellsL la μ.parts := by
      intro u hu
      rw [mem_skew_q] at hu ⊢; rw [hD] at hu
      exact ⟨hu.1, hu.2.1, by omega⟩
    rw [← zero_ext_card_q la μ.parts (addBoxes μ.parts t) k hsub ?_, Fintype.card_subtype]
    · congr 1; ext π
      simp only [Finset.mem_inf, hS, mem_filter, mem_univ, true_and]
      constructor
      · intro hz u hu
        have hu2 := (mem_skew_q _ _ _).mp u.2
        rw [mem_skew_q, hD] at hu
        have hut : u.1.1 ∈ t := by
          by_contra hc
          simp only [hc, if_false, add_zero] at hu
          exact hu ⟨hu2.1, hu2.2.1, hu2.2.2⟩
        simp only [hut, if_true] at hu
        refine hz _ hut u (Prod.ext rfl ?_)
        simp only
        by_contra hc
        exact hu ⟨hu2.1, hu2.2.1, by omega⟩
      · intro hz i hi u hu
        apply hz u
        rw [mem_skew_q, hD, hu]
        simp only [hi, if_true]; omega
    · intro u v hu hv hrel
      rw [mem_skew_q] at hu hv ⊢
      refine ⟨hv.1, hv.2.1, ?_⟩
      rw [← hν] at hu ⊢
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; omega
      · by_cases hl : u.1 + 1 ≤ ν.len
        · have := gap_q ν 1 u.1 hl
          simp only [SP.part] at this; rw [h1]; omega
        · have := part_eq_zero_q ν (i := u.1 + 1) (by omega)
          simp only [SP.part] at this; rw [h1, this]; omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (·.Nonempty)] at hIE
  have hE : (minRows la μ.parts).powerset.filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact empty_subset _, h⟩⟩
  rw [hE, sum_singleton, hL] at hIE
  simp only [card_empty, pow_zero, one_mul, Finset.inf_empty, Finset.top_eq_univ, card_univ] at hIE
  have hT : (Fintype.card (RP la μ.parts k) : ℤ) = rppCount la μ.parts k := rfl
  rw [hT] at hIE
  have hsum : ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * (rppCount la (addBoxes μ.parts A) k : ℤ) =
      - ∑ t ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ t.card * ((t.inf S).card : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [hR t ht.1 ht.2]
    obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by have := ht.2.card_pos; omega⟩
    rw [hm]; simp [pow_succ]
  rw [hsum]
  push_cast at hIE ⊢
  linarith

theorem lem_rpprec_q (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - X ^ (la.size - μ.size)) * rppL la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * rppL la (addBoxes μ.parts A) := by
  ext k
  have hneg : ∀ (m : ℕ) (f : ℚ⟦X⟧), coeff k ((-1) ^ m * f) = (-1) ^ m * coeff k f := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih => intro f; rw [pow_succ, mul_assoc, ih, neg_one_mul, map_neg, pow_succ]; ring
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_sum]
  simp only [hneg, coeff_rppL_q]
  have := congrArg (Int.cast : ℤ → ℚ) (rpprec_count_q la μ h k)
  push_cast at this
  exact this

/-- **Lemma (rpprec).** Proof: Naruse–Okada [NO, proof of Thm 5.2] (argument reproduced). -/
theorem lem_rpprec (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - X ^ (la.size - μ.size)) * rppL la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * rppL la (addBoxes μ.parts A) :=
  lem_rpprec_q la μ h hs

/-! ## Proof of Theorem (thm:q) and of the corollary -/

/-! ### Uniqueness for the recursion of Lemma (point)(iii) -/

section Rec
variable {K : Type*} [Field K]

/-- The recursion of Lemma (point)(iii) / Lemma (rpprec), with `Q k` in place of `q^k`. -/
def RecQ (la : SP) (Q : ℕ → K) (G : List ℕ → K) : Prop :=
  ∀ μ : SP, μ.Subset la → μ.size < la.size →
    (1 - Q (la.size - μ.size)) * G μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * G (addBoxes μ.parts A)

theorem rec_zero_q (la : SP) (Q : ℕ → K) (hQ : ∀ k, 0 < k → Q k ≠ 1) (D : List ℕ → K)
    (hD : RecQ la Q D) (h0 : D la.parts = 0) :
    ∀ m, ∀ μ : SP, μ.Subset la → la.size - μ.size = m → D μ.parts = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro μ hμ hm
    by_cases hs : μ.size < la.size
    · have hr := hD μ hμ hs
      have hne : (1 - Q (la.size - μ.size)) ≠ 0 := sub_ne_zero.mpr (hQ _ (by omega)).symm
      rw [sum_eq_zero] at hr
      · exact (mul_eq_zero.mp hr).resolve_left hne
      intro A hA
      simp only [mem_filter, mem_powerset] at hA
      obtain ⟨ν, hν, hνla, hνs⟩ := addBoxes_sp_q la μ hμ A hA.1 hA.2
      rw [← hν, ih (la.size - ν.size) (by have := size_le_q hνla; omega) ν hνla rfl, mul_zero]
    · rw [eq_of_size_q hμ (by omega), h0]

theorem rec_unique_q (la : SP) (Q : ℕ → K) (hQ : ∀ k, 0 < k → Q k ≠ 1) (G H : List ℕ → K)
    (hG : RecQ la Q G) (hH : RecQ la Q H) (μ : SP) (hμ : μ.Subset la) :
    G μ.parts * H la.parts = H μ.parts * G la.parts := by
  have hD : RecQ la Q (fun l => G l * H la.parts - H l * G la.parts) := by
    intro ν hν hs
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hG ν hν hs, hH ν hν hs, sum_mul, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => by ring
  have := rec_zero_q la Q hQ _ hD (by ring) _ μ hμ rfl
  simpa [sub_eq_zero] using this

end Rec

/-! ### Theorem (thm:q) and the corollary from the lemmas -/

theorem rppL_self_q (la : SP) : rppL la la.parts = 1 := by
  classical
  have hE : IsEmpty (skewCellsL la la.parts) := ⟨fun u => by
    have h1 := u.2
    simp only [skewCellsL, SP.cells, mem_filter, mem_product, mem_range] at h1
    simp only [SP.part] at h1; omega⟩
  ext k
  simp only [rppL, coeff_mk, coeff_one]
  have hiff : ∀ π : skewCellsL la la.parts → Fin (k + 1),
      (IsRPP la la.parts (fun u => (π u).val) ∧ ∑ u, (π u).val = k) ↔ k = 0 := by
    intro π
    simp only [IsRPP, IsEmpty.forall_iff, and_self, true_and, univ_eq_empty, sum_empty]
    exact eq_comm
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
  by_cases hk : k = 0 <;> simp [hk]

/-- `q^k` in `ℚ((q))`. -/
noncomputable abbrev Qls (k : ℕ) : LaurentSeries ℚ := (HahnSeries.ofPowerSeries ℤ ℚ X) ^ k

theorem Qls_ne_one_q (k : ℕ) (hk : 0 < k) : Qls k ≠ 1 := by
  intro h
  rw [Qls, ← map_pow, ← map_one (HahnSeries.ofPowerSeries ℤ ℚ)] at h
  have := congrArg (PowerSeries.coeff 0) (HahnSeries.ofPowerSeries_injective h)
  simp [coeff_X_pow] at this
  omega

/-- The embedding `ℚ(q) → ℚ((q))` as a ring homomorphism. -/
noncomputable def iotaQ : RatFunc ℚ →+* LaurentSeries ℚ where
  toFun f := (f : LaurentSeries ℚ)
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

theorem iota_qq_q : iotaQ qq = HahnSeries.ofPowerSeries ℤ ℚ X := by
  rw [HahnSeries.ofPowerSeries_X]; exact RatFunc.coe_X

theorem rec_rpp_q (la : SP) : RecQ la Qls (fun l => HahnSeries.ofPowerSeries ℤ ℚ (rppL la l)) := by
  intro μ hμ hs
  have := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (lem_rpprec la μ hμ hs)
  simpa only [map_mul, map_sub, map_one, map_sum, map_pow, map_neg] using this

theorem rec_F_q (la : SP) : RecQ la Qls (fun l => iotaQ (Fpt la l)) := by
  intro μ hμ hs
  have := congrArg (iotaQ) ((lem_point la).2.2.2 μ hμ hs)
  simpa only [map_mul, map_sub, map_one, map_sum, map_pow, map_neg, iota_qq_q] using this

theorem empty_subset_q (la : SP) : SP.empty.Subset la :=
  ⟨Nat.zero_le _, fun i => by simp [SP.empty, SP.part]⟩

theorem cor_q_q (la μ : SP) (h : μ.Subset la) :
    (HahnSeries.ofPowerSeries ℤ ℚ (rppL la μ.parts) =
        HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (Fpt la μ.parts : LaurentSeries ℚ)) ∧
      HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (FlamFormula la : LaurentSeries ℚ) = 1 := by
  have key := rec_unique_q la Qls Qls_ne_one_q _ _ (rec_rpp_q la) (rec_F_q la)
  have hla : HahnSeries.ofPowerSeries ℤ ℚ (rppL la la.parts) = 1 := by rw [rppL_self_q, map_one]
  have hP := lem_point la
  have h0' : HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * iotaQ (Fpt la la.parts) = 1 := by
    have := key SP.empty (empty_subset_q la)
    rw [hla, mul_one, show SP.empty.parts = [] from rfl, hP.2.1, map_one] at this
    exact this
  refine ⟨?_, by rw [← hP.2.2.1]; exact h0'⟩
  have hm := key μ h
  rw [hla, mul_one] at hm
  show _ = _ * iotaQ (Fpt la μ.parts)
  rw [← hm, mul_left_comm, h0', mul_one]

theorem qRHS_eq_q (la μ : SP) (h : μ.Subset la) :
    HahnSeries.ofPowerSeries ℤ ℚ (qRHS la μ) = (Fpt la μ.parts : LaurentSeries ℚ) := by
  classical
  set ι := iotaQ with hι
  rw [← lem_GBvalue la μ h]
  rw [show ((∑ T ∈ SP.MSTPL la.len μ.parts, qq ^ pq la T * ∏ u, (1 - qq ^ wq la u (T u)) :
      RatFunc ℚ) : LaurentSeries ℚ) =
      ∑ T ∈ SP.MSTPL la.len μ.parts, (ι qq) ^ pq la T * ∏ u, (1 - (ι qq) ^ wq la u (T u)) by
    show ι _ = _
    simp only [map_sum, map_mul, map_prod, map_sub, map_one, map_zpow₀]]
  rw [collapse_gen_q (fun z => (ι qq) ^ z) (by simp) la μ, qRHS]
  simp only [map_sum, map_mul, map_prod, map_sub, map_one, map_pow]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hp, hw⟩ := soot_exponents_nonneg la μ h T hT
  rw [iota_qq_q, ← zpow_natCast, Int.toNat_of_nonneg hp]
  congr 1
  refine prod_congr rfl fun u _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (by have := (hw u).1; omega)]

theorem thm_q_q (la μ : SP) (h : μ.Subset la) : rppL la μ.parts = rppL la [] * qRHS la μ := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, qRHS_eq_q la μ h]
  exact (cor_q_q la μ h).1

/-- **Theorem (thm:q)** (shifted `q`-Okounkov–Olshanski formula):
  `rpp_{λ/μ} = rpp_λ · ∑_{T ∈ SOOT} q^{p(T)} ∏_u (1 - q^{w(u,T(u))})`. -/
theorem thm_q (la μ : SP) (h : μ.Subset la) : rppL la μ.parts = rppL la [] * qRHS la μ :=
  thm_q_q la μ h

/-- **Corollary** after Theorem (thm:q): (a) `rpp_{λ/μ} / rpp_λ = F(λ, μ)`;
  (b) `rpp_λ^{-1} = F(λ, λ)` (product formula). Stated in Laurent series. -/
theorem cor_q (la μ : SP) (h : μ.Subset la) :
    (HahnSeries.ofPowerSeries ℤ ℚ (rppL la μ.parts) =
        HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (Fpt la μ.parts : LaurentSeries ℚ)) ∧
      HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (FlamFormula la : LaurentSeries ℚ) = 1 :=
  cor_q_q la μ h

/-! ## Lemma (hookrows) -/

open Classical in
/-- **Lemma (hookrows).** Rows `i` 0-based; paper column `j = i + 1 + t`. -/
theorem lem_hookrows (la : SP) (i t : ℕ) (hu : (i, t) ∈ SP.cells la) :
    (i + 1 + t < la.len →
      (SP.hookCells la (i, t)).val.map (·.2) =
        (range (la.part i)).val + (range (la.part (i + t + 1))).val) ∧
    (la.len ≤ i + 1 + t →
      (SP.hookCells la (i, t)).val.map (·.2) =
        (Ico (la.part i - (SP.hookCells la (i, t)).card) (la.part i)).val) ∧
    (((range (la.part i)).filter fun t' => la.len ≤ i + 1 + t').image
        (fun t' => (SP.hookCells la (i, t')).card) =
      (Icc 1 (la.part i)).filter fun h => ∀ k, i < k → k < la.len → h ≠ la.part i - la.part k) := by
  have hi : i < la.len := ((SP.mem_cells_hr la).mp hu).1
  have ht : t < la.part i := ((SP.mem_cells_hr la).mp hu).2
  refine ⟨fun hJ => ?_, fun hJ => la.hook_contents_unbent hi ht hJ, ?_⟩
  · rw [show i + t + 1 = i + 1 + t by omega]
    exact la.hook_contents_bent ht hJ
  · have h := la.image_hookLenU hi
    unfold SP.unbentLens SP.unbentDom at h
    rw [← h]
    apply Finset.image_congr
    intro t' ht'
    simp only [Finset.coe_filter, mem_range, Set.mem_ofPred_eq] at ht'
    exact la.hook_card_unbent hi ht'.1 ht'.2

/-! ## Theorem (thm:qmulti) -/

open Classical in
/-- `R_{λ/l}(t) = ∑_π ∏_u t_{c(u)}^{π(u)}` in `ℚ[[t_0, t_1, …]]`. -/
noncomputable def Rt (la : SP) (l : List ℕ) : MvPowerSeries ℕ ℚ :=
  fun e => (Fintype.card {π : skewCellsL la l → Fin (∑ c ∈ e.support, e c + 1) //
    IsRPP la l (fun u => (π u).val) ∧ ∀ c, ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c),
      (π u).val = e c} : ℚ)

/-- `∑_{c' ∈ S} e_{c'}` as an exponent vector. -/
noncomputable def expOf (S : Finset ℕ) : ℕ →₀ ℕ := ∑ c ∈ S, Finsupp.single c 1

/-- Exponent of `M(u, x)`: `Z_L/Z_c` for unprimed `x`, `Z_L Z_c` for primed `x` (`L = L(x)`). -/
noncomputable def expM (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (u : Cell ℓ μf)
    (x : Fin la.len × Bool) : ℕ →₀ ℕ :=
  if x.2 then expOf (range (Lof la x)) + expOf (range (content u))
  else expOf (Ico (content u) (Lof la x))

/-- `P_T = ∏_u ∏_{x ∈ I_T(u), x < T(u)} M(u, x)`. -/
noncomputable def PTexp (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (T : Filling la.len ℓ μf) : ℕ →₀ ℕ :=
  ∑ u, ∑ x ∈ (ISet T u).filter (fun x => lcode x < lcode (T u)), expM la u x

/-! ## The content-multivariate form: the field and the monomials `Z_c` -/

noncomputable instance instIsDomainMvPS_q : IsDomain (MvPowerSeries ℕ ℚ) :=
  NoZeroDivisors.to_isDomain _

/-- The field of fractions of `ℚ[[t_0, t_1, …]]`. -/
abbrev TField := FractionRing (MvPowerSeries ℕ ℚ)

/-- `Frac ℚ[[t]]` has characteristic `0` (needed for [IN13, Def. 2.1], which divides by
  `(n - r)!`). -/
instance instCharZeroTField_q : CharZero TField := algebraRat.charZero TField

/-- The embedding `ℚ[[t]] → Frac ℚ[[t]]`. -/
noncomputable def iotaT : MvPowerSeries ℕ ℚ →+* TField := algebraMap _ _

theorem iotaT_inj : Function.Injective iotaT := IsFractionRing.injective _ _

theorem expOf_apply (S : Finset ℕ) (c : ℕ) : expOf S c = if c ∈ S then 1 else 0 := by
  classical
  unfold expOf
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_ite_eq']

theorem expOf_range_add (a b : ℕ) (h : a ≤ b) :
    expOf (range a) + expOf (Ico a b) = expOf (range b) := by
  unfold expOf; exact Finset.sum_range_add_sum_Ico _ h

theorem monomial_inj_q {e e' : ℕ →₀ ℕ}
    (h : MvPowerSeries.monomial e (1 : ℚ) = MvPowerSeries.monomial e' 1) : e = e' := by
  classical
  have := congrArg (MvPowerSeries.coeff e) h
  rw [MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

theorem monomial_ne_zero_q (e : ℕ →₀ ℕ) : MvPowerSeries.monomial e (1 : ℚ) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff e) h
  rw [MvPowerSeries.coeff_monomial_same] at this
  simp at this

theorem prod_monomial_q {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    ∏ i ∈ s, MvPowerSeries.monomial (f i) (1 : ℚ) = MvPowerSeries.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, MvPowerSeries.monomial_mul_monomial, mul_one]

/-- `Z_c = t_0 t_1 ⋯ t_{c-1}`. -/
noncomputable def Zf (c : ℕ) : TField := iotaT (MvPowerSeries.monomial (expOf (range c)) 1)

theorem Zf_zero : Zf 0 = 1 := by
  unfold Zf expOf
  rw [range_zero, sum_empty, MvPowerSeries.monomial_zero_one, map_one]

theorem Zf_ne_zero (c : ℕ) : Zf c ≠ 0 :=
  (map_ne_zero_iff iotaT iotaT_inj).mpr (monomial_ne_zero_q _)

theorem Zf_inj {a b : ℕ} (h : Zf a = Zf b) : a = b := by
  have h1 := monomial_inj_q (iotaT_inj h)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := congrArg (fun e : ℕ →₀ ℕ => e a) h1
    simp only [expOf_apply, mem_range, lt_irrefl, if_false, hlt, if_true] at this
    exact zero_ne_one this
  · have := congrArg (fun e : ℕ →₀ ℕ => e b) h1
    simp only [expOf_apply, mem_range, lt_irrefl, if_false, hlt, if_true] at this
    exact one_ne_zero this

theorem Zf_mul_Ico {a b : ℕ} (h : a ≤ b) :
    Zf a * iotaT (MvPowerSeries.monomial (expOf (Ico a b)) 1) = Zf b := by
  unfold Zf
  rw [← map_mul, MvPowerSeries.monomial_mul_monomial, expOf_range_add a b h, mul_one]

theorem one_add_Zf_ne (c : ℕ) : 1 + Zf c ≠ 0 := by
  classical
  unfold Zf
  rw [← map_one iotaT, ← map_add]
  refine (map_ne_zero_iff iotaT iotaT_inj).mpr fun h => ?_
  have := congrArg (MvPowerSeries.coeff 0) h
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial, if_pos rfl, map_zero] at this
  split_ifs at this <;> norm_num at this

theorem iotaT_monomial_ne_one {e : ℕ →₀ ℕ} (he : e ≠ 0) :
    iotaT (MvPowerSeries.monomial e 1) ≠ 1 := by
  intro h
  rw [← map_one iotaT] at h
  have h1 := iotaT_inj h
  rw [← MvPowerSeries.monomial_zero_one] at h1
  exact he (monomial_inj_q h1)

/-! ## Lemma (point) with `x_a = 1 - Z_{λ_a}`, `b_c = 1 - Z_c^{-1}` -/

/-- `b'_1 = 0`, `b'_{c+1} = 1 - Z_c^{-1}`. -/
noncomputable def bZ (k : ℕ) : TField := if k ≤ 1 then 0 else 1 - (Zf (k - 1))⁻¹

/-- `x_a = 1 - Z_{λ_a}`. -/
noncomputable def xZ (la : SP) (a : Fin la.len) : TField := 1 - Zf (la.part a)

/-- `F(λ, ν)` in the content-multivariate setting. -/
noncomputable def FZ (la : SP) (ν : List ℕ) : TField := GPt (-1) (xZ la) bZ ν

theorem oplus_Z (L m : ℕ) :
    oplusK (-1 : TField) (1 - Zf L) (bZ (m + 1)) = 1 - Zf L * (Zf m)⁻¹ := by
  unfold oplusK bZ
  rcases m with _ | m
  · simp [Zf_zero]
  · rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; ring

theorem one_sub_bZ (m : ℕ) : 1 + -1 * bZ (m + 1) = (Zf m)⁻¹ := by
  unfold bZ
  rcases m with _ | m
  · simp [Zf_zero]
  · rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; ring

theorem facK_Z (L k : ℕ) :
    facK (-1 : TField) (1 - Zf L) bZ k = ∏ m ∈ range k, (1 - Zf L * (Zf m)⁻¹) := by
  unfold facK; exact prod_congr rfl fun m _ => oplus_Z L m

theorem facK_zero_Z (L k : ℕ) (h : L < k) : facK (-1 : TField) (1 - Zf L) bZ k = 0 := by
  rw [facK_Z]
  apply prod_eq_zero (mem_range.mpr h)
  rw [mul_inv_cancel₀ (Zf_ne_zero _), sub_self]

theorem pi_Z (a b : ℕ) :
    piK (-1 : TField) (1 - Zf a) (1 - Zf b) = (1 - Zf a * Zf b) / (1 - Zf a * (Zf b)⁻¹) := by
  have hb : Zf b ≠ 0 := Zf_ne_zero b
  have h1 : oplusK (-1 : TField) (1 - Zf a) (1 - Zf b) = 1 - Zf a * Zf b := by
    unfold oplusK; ring
  have h2 : ominusK (-1 : TField) (1 - Zf a) (1 - Zf b) = 1 - Zf a * (Zf b)⁻¹ := by
    unfold ominusK
    have hd : (1 + -1 * (1 - Zf b)) = Zf b := by ring
    have hn : (1 - Zf a) - (1 - Zf b) = Zf b - Zf a := by ring
    rw [hd, hn, sub_div, div_self hb, div_eq_mul_inv]
  unfold piK; rw [h1, h2]

theorem exists_bad_row_q (la ν : SP) (hns : ¬ ν.Subset la) (hlen : ν.len ≤ la.len)
    (a : Fin ν.parts.length ↪ Fin la.len) :
    ∃ i : Fin ν.parts.length, la.part (a i) < ν.parts.get i := by
  by_contra hcon; push_neg at hcon
  apply hns; refine ⟨hlen, fun i => ?_⟩
  by_cases hi : i < ν.len
  · by_contra hlt; push_neg at hlt
    have hmap : ∀ j : Fin ν.parts.length, j.val ≤ i → (a j).val < i := by
      intro j hj
      by_contra hge; push_neg at hge
      have h1 := hcon j
      have g1 := gap_q la ((a j).val - i) i (by have := (a j).isLt; omega)
      have g2 := gap_q ν (i - j.val) j.val (by omega)
      rw [show i + ((a j).val - i) = (a j).val by omega] at g1
      rw [show j.val + (i - j.val) = i by omega] at g2
      rw [get_eq_part_q] at h1
      omega
    have hinj : Function.Injective (fun k : Fin (i + 1) =>
        (⟨(a ⟨k.val, by have := k.isLt; simp only [SP.len] at hi; omega⟩).val,
          hmap _ (by have := k.isLt; simp only; omega)⟩ : Fin i)) := by
      intro x y hxy
      have := a.injective (Fin.ext (Fin.mk.inj hxy))
      exact Fin.ext (Fin.mk.inj this)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  · rw [part_eq_zero_q ν (by omega)]; exact Nat.zero_le _

theorem exists_bad_row_self_q (la : SP) (a : Fin la.parts.length ↪ Fin la.len)
    (hne : a ≠ (Function.Embedding.refl _ : Fin la.parts.length ↪ Fin la.len)) :
    ∃ i : Fin la.parts.length, la.part (a i) < la.parts.get i := by
  have hlen : la.parts.length = la.len := rfl
  by_contra hcon; push_neg at hcon
  apply hne
  have hfix : ∀ m, ∀ i : Fin la.parts.length, i.val = m → (a i).val = i.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him
      have h1 := hcon i
      rw [get_eq_part_q] at h1
      have hle : (a i).val ≤ i.val := by
        by_contra hgt; push_neg at hgt
        have g := gap_q la ((a i).val - i.val) i.val (by have := (a i).isLt; omega)
        rw [show i.val + ((a i).val - i.val) = (a i).val by omega] at g
        omega
      rcases Nat.lt_or_ge (a i).val i.val with hlt | hge
      · have h2 := ih (a i).val (by omega) ⟨(a i).val, by have := i.isLt; omega⟩ rfl
        have h3 : a ⟨(a i).val, by have := i.isLt; omega⟩ = a i := Fin.ext h2
        have h4 := congrArg Fin.val (a.injective h3)
        simp only at h4; omega
      · omega
  ext i
  rw [hfix _ i rfl]; rfl

theorem point_term_zero_Z (la : SP) (ν : List ℕ) (a : Fin ν.length ↪ Fin la.len)
    (i : Fin ν.length) (hi : la.part (a i) < ν.get i) :
    (∏ i, facK (-1 : TField) (xZ la (a i)) bZ (ν.get i)) *
      (∏ i, ∏ i', if i < i' then piK (-1 : TField) (xZ la (a i)) (xZ la (a i')) else 1) *
      (∏ i, ∏ j, if j ∈ Set.range a then 1 else piK (-1 : TField) (xZ la (a i)) (xZ la j)) = 0 := by
  apply mul_eq_zero_of_left; apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ i)
  unfold xZ; exact facK_zero_Z _ _ hi

theorem point_i_Z (la ν : SP) (hlen : ν.len ≤ la.len) (hns : ¬ ν.Subset la) :
    FZ la ν.parts = 0 := by
  unfold FZ GPt
  apply sum_eq_zero; intro a _
  obtain ⟨i, hi⟩ := exists_bad_row_q la ν hns hlen a
  exact point_term_zero_Z la ν.parts a i hi

theorem point_empty_Z (la : SP) : FZ la [] = 1 := by
  unfold FZ GPt
  simp

/-- The value `F(λ, λ)` in the content-multivariate setting. -/
noncomputable def FlamZ (la : SP) : TField :=
  (∏ i ∈ range la.len, ∏ m ∈ range (la.part i), (1 - Zf (la.part i) * (Zf m)⁻¹)) *
    ∏ i ∈ range la.len, ∏ j ∈ range la.len,
      if i < j then (1 - Zf (la.part i) * Zf (la.part j)) /
        (1 - Zf (la.part i) * (Zf (la.part j))⁻¹) else 1

theorem point_ii_Z (la : SP) : FZ la la.parts = FlamZ la := by
  unfold FZ GPt
  refine (Finset.sum_eq_single (Function.Embedding.refl _ : Fin la.parts.length ↪ Fin la.len)
    ?_ ?_).trans ?_
  rotate_left 2
  · rw [← mul_one (FlamZ la)]
    unfold FlamZ
    simp only [Finset.prod_range]
    congr 1
    · congr 1
      · refine prod_congr rfl fun i _ => ?_
        change facK (-1 : TField) (1 - Zf (la.part i)) bZ (la.parts.get i) = _
        rw [get_eq_part_q, facK_Z, Finset.prod_range]
      · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
        change (if i < j then piK (-1 : TField) (1 - Zf (la.part i)) (1 - Zf (la.part j)) else 1) =
          if (i : ℕ) < (j : ℕ) then
            (1 - Zf (la.part i) * Zf (la.part j)) / (1 - Zf (la.part i) * (Zf (la.part j))⁻¹)
          else 1
        by_cases hij : i < j
        · rw [if_pos hij, if_pos (Fin.lt_def.mp hij), pi_Z]
        · rw [if_neg hij, if_neg (fun h => hij (Fin.lt_def.mpr h))]
    · refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
      rw [if_pos ⟨j, rfl⟩]
  · intro a _ hne
    obtain ⟨i, hi⟩ := exists_bad_row_self_q la a hne
    exact point_term_zero_Z la la.parts a i hi
  · intro h; exact absurd (mem_univ _) h

theorem xZ_inj (la : SP) : Function.Injective (xZ la) := by
  intro i j hij
  unfold xZ at hij
  have h1 := Zf_inj (sub_right_injective hij)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
  · have g := gap_q la (j.val - i.val) i.val (by have := j.isLt; omega)
    rw [show i.val + (j.val - i.val) = j.val by omega] at g; omega
  · have g := gap_q la (i.val - j.val) j.val (by have := i.isLt; omega)
    rw [show j.val + (i.val - j.val) = i.val by omega] at g; omega

/-- The exponent vector of `t[λ/l] = ∏_{u ∈ λ/l} t_{c(u)}`. -/
noncomputable def dskew (la : SP) (l : List ℕ) : ℕ →₀ ℕ :=
  ∑ v ∈ skewCellsL la l, Finsupp.single v.2 1

theorem dskew_eq_q (la μ : SP) :
    dskew la μ.parts = ∑ i ∈ range la.len, expOf (Ico (μ.part i) (la.part i)) := by
  classical
  unfold dskew
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := range la.len)
    (fun u hu => mem_range.mpr ((mem_skew_q la μ.parts u).mp hu).1)]
  refine sum_congr rfl fun i hi => ?_
  have : (skewCellsL la μ.parts).filter (fun u => u.1 = i) =
      (Ico (μ.part i) (la.part i)).image (fun c => (i, c)) := by
    ext u
    simp only [mem_filter, mem_skew_q, mem_image, mem_Ico, SP.part]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, rfl⟩; exact ⟨u.2, ⟨h3, h2⟩, rfl⟩
    · rintro ⟨c, ⟨h3, h2⟩, rfl⟩; exact ⟨⟨mem_range.mp hi, h2, h3⟩, rfl⟩
  rw [this, sum_image (fun a _ b _ hab => by simpa using hab)]
  rfl

theorem Zprod_q (la μ : SP) (h : μ.Subset la) :
    ∏ i : Fin la.len, Zf (la.part i) =
      (∏ i ∈ range μ.len, Zf (μ.part i)) * iotaT (MvPowerSeries.monomial (dskew la μ.parts) 1) := by
  have h1 : ∏ i ∈ range μ.len, Zf (μ.part i) = ∏ i ∈ range la.len, Zf (μ.part i) := by
    apply prod_subset (range_subset_range.mpr h.1)
    intro i _ hi
    rw [part_eq_zero_q μ (by simpa using hi), Zf_zero]
  rw [h1, dskew_eq_q, ← prod_monomial_q, map_prod, ← prod_mul_distrib,
    ← Finset.prod_range (fun i => Zf (la.part i))]
  exact prod_congr rfl fun i _ => (Zf_mul_Ico (h.2 i)).symm

theorem dskew_ne_zero_q (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    dskew la μ.parts ≠ 0 := by
  classical
  have hc := card_skew_q la μ h
  have hne : (skewCellsL la μ.parts).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  intro h0
  have := congrArg (fun e : ℕ →₀ ℕ => e v.2) h0
  simp only [dskew, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this
  have h1 := (sum_eq_zero_iff.mp this) v hv
  simp at h1

theorem point_iii_Z (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - iotaT (MvPowerSeries.monomial (dskew la μ.parts) 1)) * FZ la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * FZ la (addBoxes μ.parts A) := by
  have K := kchev_field_q (-1 : TField) (xZ la) bZ (by norm_num) (by simp [bZ]) (xZ_inj la)
    (fun i => by
      have : (2 : TField) + -1 * xZ la i = 1 + Zf (la.part i) := by unfold xZ; ring
      rw [this]; exact one_add_Zf_ne _)
    (fun k => by
      rcases k with _ | k
      · simp [bZ]
      · rw [one_sub_bZ]; exact inv_ne_zero (Zf_ne_zero _)) μ h.1
  have hL : ∏ i, (1 + -1 * xZ la i) = ∏ i : Fin la.len, Zf (la.part i) :=
    prod_congr rfl fun i _ => by unfold xZ; ring
  have hM : (∏ i ∈ range μ.len, (1 + -1 * bZ (μ.part i + 1)))⁻¹ = ∏ i ∈ range μ.len, Zf (μ.part i) := by
    rw [← Finset.prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [one_sub_bZ, inv_inv]
  rw [hL, hM, Zprod_q la μ h] at K
  have hsub := minRows_sub_addRows_q la μ h
  have hres : ∑ A ∈ (addRows la.len μ.parts).powerset,
        (-1 : TField) ^ A.card * GPt (-1) (xZ la) bZ (addBoxes μ.parts A) =
      ∑ A ∈ (minRows la μ.parts).powerset, (-1 : TField) ^ A.card * FZ la (addBoxes μ.parts A) := by
    symm
    apply sum_subset (powerset_mono.mpr hsub)
    intro A hA hnot
    rw [mem_powerset] at hA hnot
    obtain ⟨i, hiA, hi⟩ := not_subset.mp hnot
    obtain ⟨ν, hν, hνlen⟩ := addBoxes_sp'_q la.len μ h.1 A hA
    have hz : FZ la ν.parts = 0 := by
      apply point_i_Z la ν hνlen
      intro hsubν
      apply hi
      have h1 := hsubν.2 i
      simp only [SP.part, hν] at h1
      rw [getD_addBoxes_q μ.parts A (hA.trans (filter_subset _ _)), if_pos hiA] at h1
      have hiR := hA hiA
      simp only [addRows, mem_filter, mem_range] at hiR
      simp only [minRows, mem_filter, mem_range]
      exact ⟨hiR.1, hiR.2.1, h1⟩
    rw [← hν]
    show _ * FZ la ν.parts = 0
    rw [hz, mul_zero]
  rw [hres, ← Finset.sum_filter_add_sum_filter_not _ (·.Nonempty)] at K
  have hE : (minRows la μ.parts).powerset.filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact empty_subset _, h⟩⟩
  rw [hE, sum_singleton, card_empty, pow_zero, one_mul, addBoxes_empty_q] at K
  have hsum : ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : TField) ^ (A.card - 1) * FZ la (addBoxes μ.parts A) =
      - ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : TField) ^ A.card * FZ la (addBoxes μ.parts A) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by have := ht.2.card_pos; omega⟩
    rw [hm]; simp [pow_succ]
  rw [hsum]
  have hμ0 : ∏ i ∈ range μ.len, Zf (μ.part i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Zf_ne_zero _
  have hF : GPt (-1 : TField) (xZ la) bZ μ.parts = FZ la μ.parts := rfl
  rw [hF, mul_assoc] at K
  have K2 := mul_left_cancel₀ hμ0 K
  linear_combination -K2


/-! ## Lemma (GBvalue), content-multivariate -/

/-- `M(u, x)` in the field: `Z_L / Z_c` (unprimed), `Z_L Z_c` (primed). -/
noncomputable def Mf (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (u : Cell ℓ μf)
    (y : Fin la.len × Bool) : TField :=
  if y.2 then Zf (Lof la y) * Zf (content u) else Zf (Lof la y) * (Zf (content u))⁻¹

theorem Mf_eq_one_q (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (u : Cell ℓ μf) (y : Fin la.len × Bool)
    (hw : wq la u y = 0) : Mf la u y = 1 := by
  unfold wq at hw
  unfold Mf
  cases hy : y.2
  · simp only [hy, Bool.false_eq_true, if_false] at hw ⊢
    have : Lof la y = content u := by omega
    rw [this, mul_inv_cancel₀ (Zf_ne_zero _)]
  · simp only [hy, if_true] at hw ⊢
    have h1 : Lof la y = 0 := by omega
    have h2 : content u = 0 := by omega
    rw [h1, h2, Zf_zero, mul_one]

theorem Mf_eq_q (la : SP) {ℓ : ℕ} {μf : Fin ℓ → ℕ} (u : Cell ℓ μf) (y : Fin la.len × Bool)
    (hw : 0 ≤ wq la u y) : Mf la u y = iotaT (MvPowerSeries.monomial (expM la u y) 1) := by
  unfold wq at hw
  unfold Mf expM
  cases hy : y.2
  · simp only [hy, Bool.false_eq_true, if_false] at hw ⊢
    have hle : content u ≤ Lof la y := by omega
    rw [← Zf_mul_Ico hle, mul_comm, ← mul_assoc, inv_mul_cancel₀ (Zf_ne_zero _), one_mul]
  · simp only [if_true]
    unfold Zf
    rw [← map_mul, MvPowerSeries.monomial_mul_monomial, mul_one]

theorem GBvalue_Z (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, ∏ u, ((1 - Mf la u (T u)) *
        ∏ x ∈ (ISet T u).filter (fun x => lcode x < lcode (T u)), Mf la u x) =
      FZ la μ.parts := by
  classical
  have hrev : (fun k : Fin la.len => (1 : TField) - Zf (Lof la (k, false))) =
      xZ la ∘ Fin.revPerm := by
    funext k
    simp only [Function.comp, Fin.revPerm_apply, xZ, Lof, SP.toStrictPart, Fin.val_rev]
    congr 2
  have hω : ∀ (u : Cell μ.parts.length (fun i => μ.parts.get i)) (y : Fin la.len × Bool),
      (if y.2 then ominusK (-1 : TField) (1 - Zf (Lof la (y.1, false))) (bZ (content u + 1))
        else oplusK (-1 : TField) (1 - Zf (Lof la (y.1, false))) (bZ (content u + 1))) =
      1 - Mf la u y := by
    intro u y
    have hc : Zf (content u) ≠ 0 := Zf_ne_zero _
    have hL : Lof la y = Lof la (y.1, false) := rfl
    unfold Mf
    cases hy : y.2
    · simp only [Bool.false_eq_true, if_false]
      rw [oplus_Z, hL]
    · simp only [if_true]
      unfold ominusK
      rw [one_sub_bZ, hL]
      have hb : bZ (content u + 1) = 1 - (Zf (content u))⁻¹ := by
        have := one_sub_bZ (content u); linear_combination -this
      rw [hb, div_eq_iff (inv_ne_zero hc)]
      field_simp
      ring
  have hIN := in13_thm91_point_q (-1 : TField)
    (fun k : Fin la.len => (1 : TField) - Zf (Lof la (k, false))) bZ (by simp [bZ])
    (by rw [hrev]; exact (xZ_inj la).comp Fin.revPerm.injective)
    (fun k => by
      rcases k with _ | k
      · simp [bZ]
      · rw [one_sub_bZ]; exact inv_ne_zero (Zf_ne_zero _)) μ h.1
  simp only [hω] at hIN
  rw [hrev, GPt_perm_q] at hIN
  have hC := collapse_strict_q la.len μ (fun u y => (1 : TField) - Mf la u y)
  unfold FZ
  rw [hIN, hC]
  refine sum_congr rfl fun T _ => prod_congr rfl fun u _ => ?_
  congr 1
  exact prod_congr rfl fun y _ => by ring

/-- The right side of Theorem (thm:qmulti) is `F(λ, μ)`. -/
theorem qmulti_rhs_q (la μ : SP) (h : μ.Subset la) :
    iotaT (∑ T ∈ SP.SOOTL la μ.parts, MvPowerSeries.monomial (PTexp la T) 1 *
      ∏ u, (1 - MvPowerSeries.monomial (expM la u (T u)) 1)) = FZ la μ.parts := by
  classical
  rw [← GBvalue_Z la μ h]
  have hcol : ∑ T ∈ SP.MSTPL la.len μ.parts, ∏ u, ((1 - Mf la u (T u)) *
        ∏ x ∈ (ISet T u).filter (fun x => lcode x < lcode (T u)), Mf la u x) =
      ∑ T ∈ SP.SOOTL la μ.parts, ∏ u, ((1 - Mf la u (T u)) *
        ∏ x ∈ (ISet T u).filter (fun x => lcode x < lcode (T u)), Mf la u x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T hT hnot
    simp only [SP.MSTPL, MSTP, mem_filter, mem_univ, true_and] at hT
    obtain ⟨u, hu⟩ := exists_wq_zero_q la μ T hT hnot
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    rw [Mf_eq_one_q la u (T u) hu, sub_self, zero_mul]
  rw [hcol, map_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨_, hw⟩ := soot_exponents_nonneg la μ h T hT
  rw [map_mul, map_prod, prod_mul_distrib, mul_comm]
  congr 1
  · refine prod_congr rfl fun u _ => ?_
    rw [map_sub, map_one, Mf_eq_q la u (T u) (by have := (hw u).1; omega)]
  · unfold PTexp
    rw [← prod_monomial_q, map_prod]
    refine prod_congr rfl fun u _ => ?_
    rw [← prod_monomial_q, map_prod]
    refine prod_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    rw [Mf_eq_q la u x ((hw u).2 x hx.1 hx.2)]

/-! ## The recursion with a general factor, and Theorem (thm:qmulti) -/

section RecG
variable {K : Type*} [Field K]

/-- The recursion of Lemma (point)(iii) with a factor `1 - Qm μ` depending on `μ`. -/
def RecG (la : SP) (Qm : SP → K) (G : List ℕ → K) : Prop :=
  ∀ μ : SP, μ.Subset la → μ.size < la.size →
    (1 - Qm μ) * G μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * G (addBoxes μ.parts A)

theorem recG_zero_q (la : SP) (Qm : SP → K)
    (hQ : ∀ μ : SP, μ.Subset la → μ.size < la.size → Qm μ ≠ 1) (D : List ℕ → K)
    (hD : RecG la Qm D) (h0 : D la.parts = 0) :
    ∀ m, ∀ μ : SP, μ.Subset la → la.size - μ.size = m → D μ.parts = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro μ hμ hm
    by_cases hs : μ.size < la.size
    · have hr := hD μ hμ hs
      have hne : (1 - Qm μ) ≠ 0 := sub_ne_zero.mpr (hQ μ hμ hs).symm
      rw [sum_eq_zero] at hr
      · exact (mul_eq_zero.mp hr).resolve_left hne
      intro A hA
      simp only [mem_filter, mem_powerset] at hA
      obtain ⟨ν, hν, hνla, hνs⟩ := addBoxes_sp_q la μ hμ A hA.1 hA.2
      rw [← hν, ih (la.size - ν.size) (by have := size_le_q hνla; omega) ν hνla rfl, mul_zero]
    · rw [eq_of_size_q hμ (by omega), h0]

theorem recG_unique_q (la : SP) (Qm : SP → K)
    (hQ : ∀ μ : SP, μ.Subset la → μ.size < la.size → Qm μ ≠ 1) (G H : List ℕ → K)
    (hG : RecG la Qm G) (hH : RecG la Qm H) (μ : SP) (hμ : μ.Subset la) :
    G μ.parts * H la.parts = H μ.parts * G la.parts := by
  have hD : RecG la Qm (fun l => G l * H la.parts - H l * G la.parts) := by
    intro ν hν hs
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hG ν hν hs, hH ν hν hs, sum_mul, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => by ring
  have := recG_zero_q la Qm hQ _ hD (by ring) _ μ hμ rfl
  simpa [sub_eq_zero] using this

end RecG

/-! ## Lemma (rpprec), content-multivariate -/

open Classical in
/-- Reverse plane partitions of `λ/l` of content-weight `e`. -/
abbrev RPe (la : SP) (l : List ℕ) (e : ℕ →₀ ℕ) :=
  {π : skewCellsL la l → Fin (∑ c ∈ e.support, e c + 1) //
    IsRPP la l (fun u => (π u).val) ∧
      ∀ c, ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c), (π u).val = e c}

open Classical in
theorem Rt_apply_q (la : SP) (l : List ℕ) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (Rt la l) = (Fintype.card (RPe la l e) : ℚ) := rfl

open Classical in
theorem sum_filter_subtype_q (s : Finset (ℕ × ℕ)) (f : s → ℕ) (c : ℕ) :
    ∑ u ∈ univ.filter (fun u : s => u.1.2 = c), f u =
      ∑ x ∈ s, if h : x ∈ s then (if x.2 = c then f ⟨x, h⟩ else 0) else 0 := by
  rw [Finset.sum_filter]
  exact sum_subtype_eq_q s (fun u => if u.1.2 = c then f u else 0)

open Classical in
theorem total_q (la : SP) (l : List ℕ) (f : skewCellsL la l → ℕ) (e : ℕ →₀ ℕ)
    (h : ∀ c, ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c), f u = e c) :
    ∑ u, f u = ∑ c ∈ e.support, e c := by
  set S := (univ : Finset (skewCellsL la l)).image (fun u => u.1.2) with hS
  have h1 : ∑ u, f u = ∑ c ∈ S, e c := by
    rw [← sum_fiberwise_of_maps_to (g := fun u : skewCellsL la l => u.1.2) (t := S)
      (fun u _ => mem_image_of_mem _ (mem_univ u))]
    exact sum_congr rfl fun c _ => h c
  rw [h1]; symm
  apply sum_subset
  · intro c hc
    rw [Finsupp.mem_support_iff] at hc
    by_contra hcS
    apply hc
    rw [← h c]
    apply sum_eq_zero
    intro u hu
    exfalso; apply hcS
    rw [mem_filter] at hu
    exact mem_image.mpr ⟨u, mem_univ _, hu.2⟩
  · intro c _ hc; exact Finsupp.notMem_support_iff.mp hc

open Classical in
theorem dskew_apply_q (la : SP) (l : List ℕ) (c : ℕ) :
    dskew la l c = (univ.filter (fun u : skewCellsL la l => u.1.2 = c)).card := by
  unfold dskew
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  simp only [Finsupp.single_apply]
  exact (Finset.sum_coe_sort (skewCellsL la l) (fun v => if v.2 = c then 1 else 0)).symm

open Classical in
theorem zero_ext_card_e (la : SP) (l l' : List ℕ) (e : ℕ →₀ ℕ)
    (hsub : skewCellsL la l' ⊆ skewCellsL la l)
    (hup : ∀ u v : ℕ × ℕ, u ∈ skewCellsL la l' → v ∈ skewCellsL la l →
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 + 1 ∧ v.2 + 1 = u.2) → v ∈ skewCellsL la l') :
    Fintype.card {π : RPe la l e //
        ∀ u : skewCellsL la l, u.1 ∉ skewCellsL la l' → (π.1 u).val = 0} =
      Fintype.card (RPe la l' e) := by
  apply Fintype.card_congr
  refine ⟨fun π => ⟨fun u => π.1.1 ⟨u.1, hsub u.2⟩, ⟨?_, ?_⟩, ?_⟩,
    fun π' => ⟨⟨fun u => if h : u.1 ∈ skewCellsL la l' then π'.1 ⟨u.1, h⟩ else 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · intro u v h1 h2; exact π.1.2.1.1 ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ h1 h2
  · intro u v h1 h2; exact π.1.2.1.2 ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ h1 h2
  · intro c
    have hs := π.1.2.2 c
    rw [sum_filter_subtype_q] at hs ⊢
    refine Eq.trans ?_ hs
    rw [← sum_subset hsub (fun x hx hx' => by
      rw [dif_pos hx]; split_ifs
      · exact π.2 ⟨x, hx⟩ hx'
      · rfl)]
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos hx, dif_pos (hsub hx)]
  · intro u v h1 h2
    by_cases hu : u.1 ∈ skewCellsL la l'
    · have hv := hup u.1 v.1 hu v.2 (Or.inl ⟨h1, h2⟩)
      simp only [dif_pos hu, dif_pos hv]
      exact π'.2.1.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ h1 h2
    · simp [dif_neg hu]
  · intro u v h1 h2
    by_cases hu : u.1 ∈ skewCellsL la l'
    · have hv := hup u.1 v.1 hu v.2 (Or.inr ⟨h1, h2⟩)
      simp only [dif_pos hu, dif_pos hv]
      exact π'.2.1.2 ⟨u.1, hu⟩ ⟨v.1, hv⟩ h1 h2
    · simp [dif_neg hu]
  · intro c
    have hs := π'.2.2 c
    rw [sum_filter_subtype_q] at hs ⊢
    refine Eq.trans ?_ hs
    rw [← sum_subset hsub (fun x hx hx' => by rw [dif_pos hx]; simp [dif_neg hx'])]
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos (hsub hx), dif_pos hx]; simp [dif_pos hx]
  · intro u hu; simp [dif_neg hu]
  · intro π
    apply Subtype.ext; apply Subtype.ext; funext u
    by_cases hu : u.1 ∈ skewCellsL la l'
    · simp [dif_pos hu]
    · simp only [dif_neg hu]
      exact (Fin.ext (by rw [π.2 u hu]; rfl)).symm
  · intro π'
    apply Subtype.ext; funext u
    simp [dif_pos u.2]

open Classical in
theorem shift_card_e (la : SP) (l : List ℕ) (e : ℕ →₀ ℕ) :
    Fintype.card {π : RPe la l e // ∀ u, 1 ≤ (π.1 u).val} =
      if dskew la l ≤ e then Fintype.card (RPe la l (e - dskew la l)) else 0 := by
  have hfw : ∀ π : RPe la l e, (∀ u, 1 ≤ (π.1 u).val) → ∀ c,
      ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c), ((π.1 u).val - 1) + dskew la l c =
        e c := by
    intro π hπ c
    rw [dskew_apply_q, card_eq_sum_ones, ← sum_add_distrib]
    exact (sum_congr rfl fun u _ => Nat.sub_add_cancel (hπ u)).trans (π.2.2 c)
  split_ifs with hk
  · have hkc : ∀ c, dskew la l c ≤ e c := fun c => hk c
    have hfw' : ∀ π : RPe la l e, (∀ u, 1 ≤ (π.1 u).val) → ∀ c,
        ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c), ((π.1 u).val - 1) =
          (e - dskew la l) c := by
      intro π hπ c
      have := hfw π hπ c
      rw [Finsupp.tsub_apply]; omega
    have hbw : ∀ π' : RPe la l (e - dskew la l), ∀ c,
        ∑ u ∈ univ.filter (fun u : skewCellsL la l => u.1.2 = c), ((π'.1 u).val + 1) = e c := by
      intro π' c
      have h1 := π'.2.2 c
      rw [Finsupp.tsub_apply] at h1
      rw [sum_add_distrib, h1, ← card_eq_sum_ones, ← dskew_apply_q]
      have := hkc c; omega
    apply Fintype.card_congr
    refine ⟨fun π => ⟨fun u => ⟨(π.1.1 u).val - 1, ?_⟩, ⟨?_, ?_⟩, ?_⟩,
      fun π' => ⟨⟨fun u => ⟨(π'.1 u).val + 1, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · have h1 := total_q la l (fun v => (π.1.1 v).val - 1) _ (hfw' π.1 π.2)
      have h2 : (π.1.1 u).val - 1 ≤ ∑ v, ((π.1.1 v).val - 1) :=
        single_le_sum (f := fun v => (π.1.1 v).val - 1) (fun _ _ => Nat.zero_le _) (mem_univ u)
      omega
    · intro u v h1 h2
      have h : (π.1.1 u).val ≤ (π.1.1 v).val := π.1.2.1.1 u v h1 h2
      show (π.1.1 u).val - 1 ≤ (π.1.1 v).val - 1; omega
    · intro u v h1 h2
      have h : (π.1.1 u).val ≤ (π.1.1 v).val := π.1.2.1.2 u v h1 h2
      show (π.1.1 u).val - 1 ≤ (π.1.1 v).val - 1; omega
    · exact hfw' π.1 π.2
    · have h1 := total_q la l (fun v => (π'.1 v).val + 1) _ (hbw π')
      have h2 : (π'.1 u).val + 1 ≤ ∑ v, ((π'.1 v).val + 1) :=
        single_le_sum (f := fun v => (π'.1 v).val + 1) (fun _ _ => Nat.zero_le _) (mem_univ u)
      omega
    · intro u v h1 h2
      have h : (π'.1 u).val ≤ (π'.1 v).val := π'.2.1.1 u v h1 h2
      show (π'.1 u).val + 1 ≤ (π'.1 v).val + 1; omega
    · intro u v h1 h2
      have h : (π'.1 u).val ≤ (π'.1 v).val := π'.2.1.2 u v h1 h2
      show (π'.1 u).val + 1 ≤ (π'.1 v).val + 1; omega
    · exact hbw π'
    · intro u; simp
    · intro π
      apply Subtype.ext; apply Subtype.ext; funext u
      apply Fin.ext; simp only; have := π.2 u; omega
    · intro π'
      apply Subtype.ext; funext u
      apply Fin.ext; simp
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun π => hk fun c => ?_⟩
    have := hfw π.1 π.2 c; omega

/-- No zero at a minimal cell implies no zero at all. -/
theorem min_zero_raw_q (la μ : SP) (f : skewCellsL la μ.parts → ℕ) (hf : IsRPP la μ.parts f)
    (hmin : ∀ i ∈ minRows la μ.parts,
      ¬ ∀ u : skewCellsL la μ.parts, u.1 = (i, μ.parts.getD i 0) → f u = 0) :
    ∀ u, 1 ≤ f u := by
  have key : ∀ m i c (hu : (i, c) ∈ skewCellsL la μ.parts), 2 * i + c = m →
      1 ≤ f ⟨(i, c), hu⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i c hu hm
      obtain ⟨hi, hc, hμc⟩ := (mem_skew_q la μ.parts (i, c)).mp hu
      simp only at hi hc hμc
      rcases Nat.lt_or_ge (μ.parts.getD i 0) c with hlt | hge
      · have hv : (i, c - 1) ∈ skewCellsL la μ.parts :=
          (mem_skew_q _ _ _).mpr ⟨hi, by simp only; omega, by simp only; omega⟩
        have h1 := ih (2 * i + (c - 1)) (by omega) i (c - 1) hv rfl
        have h2 : f ⟨(i, c - 1), hv⟩ ≤ f ⟨(i, c), hu⟩ :=
          hf.1 ⟨(i, c - 1), hv⟩ ⟨(i, c), hu⟩ rfl (by simp only; omega)
        omega
      · have hce : c = μ.parts.getD i 0 := by omega
        by_cases hmr : i ∈ minRows la μ.parts
        · have hex := hmin i hmr
          push_neg at hex
          obtain ⟨u, hu1, hu2⟩ := hex
          subst hce
          have hue : u = ⟨(i, μ.parts.getD i 0), hu⟩ := Subtype.ext hu1
          rw [← hue]; omega
        · have hi0 : 0 < i ∧ μ.part (i - 1) ≤ μ.part i + 1 := by
            by_contra hcon
            apply hmr
            by_cases hil : i ≤ μ.len
            · exact minRows_of_q la μ hil (by have : μ.part i = μ.parts.getD i 0 := rfl; omega)
                (fun hp => by by_contra h'; exact hcon ⟨hp, by omega⟩)
            · exfalso; apply hcon
              refine ⟨by omega, ?_⟩
              rw [part_eq_zero_q μ (i := i - 1) (by omega)]; omega
          obtain ⟨hpos, hup⟩ := hi0
          have hg := gap_q la 1 (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at hg
          have hv : (i - 1, c + 1) ∈ skewCellsL la μ.parts :=
            (mem_skew_q _ _ _).mpr ⟨by simp only; omega, by simp only; omega,
              by simp only [SP.part] at hup ⊢; omega⟩
          have h1 := ih (2 * (i - 1) + (c + 1)) (by omega) (i - 1) (c + 1) hv rfl
          have h2 : f ⟨(i - 1, c + 1), hv⟩ ≤ f ⟨(i, c), hu⟩ :=
            hf.2 ⟨(i - 1, c + 1), hv⟩ ⟨(i, c), hu⟩ (by simp only; omega) (by simp only)
          omega
  intro u; exact key _ u.1.1 u.1.2 u.2 rfl


open Classical in
theorem rpprec_count_e (la μ : SP) (h : μ.Subset la) (e : ℕ →₀ ℕ) :
    (Fintype.card (RPe la μ.parts e) : ℤ) -
        (if dskew la μ.parts ≤ e then (Fintype.card (RPe la μ.parts (e - dskew la μ.parts)) : ℤ) else 0) =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * (Fintype.card (RPe la (addBoxes μ.parts A) e) : ℤ) := by
  classical
  set S : ℕ → Finset (RPe la μ.parts e) := fun i => univ.filter (fun π =>
    ∀ u : skewCellsL la μ.parts, u.1 = (i, μ.parts.getD i 0) → (π.1 u).val = 0) with hS
  have hIE := Finset.inclusion_exclusion_card_inf_compl (minRows la μ.parts) S
  have hL : ((minRows la μ.parts).inf fun i => (S i)ᶜ).card =
      if dskew la μ.parts ≤ e then Fintype.card (RPe la μ.parts (e - dskew la μ.parts)) else 0 := by
    rw [← shift_card_e la μ.parts e, Fintype.card_subtype]
    congr 1; ext π
    simp only [Finset.mem_inf, mem_compl, hS, mem_filter, mem_univ, true_and]
    constructor
    · exact min_zero_raw_q la μ (fun u => (π.1 u).val) π.2.1
    · intro hall i hi hz
      obtain ⟨_, h2, _⟩ := minRows_spec_q la μ.parts hi
      have hil : i < la.len := by
        by_contra hc; rw [part_eq_zero_q la (by omega)] at h2; omega
      have hu : (i, μ.parts.getD i 0) ∈ skewCellsL la μ.parts :=
        (mem_skew_q _ _ _).mpr ⟨hil, by simp only; omega, le_rfl⟩
      have h3 := hall ⟨_, hu⟩
      have h4 := hz ⟨_, hu⟩ rfl
      omega
  have hR : ∀ t ∈ (minRows la μ.parts).powerset, t.Nonempty →
      (t.inf S).card = Fintype.card (RPe la (addBoxes μ.parts t) e) := by
    intro t ht hne
    rw [mem_powerset] at ht
    obtain ⟨ν, hν, hνla, _⟩ := addBoxes_sp_q la μ h t ht hne
    have hD := getD_addBoxes_q μ.parts t (ht.trans (minRows_sub_q la μ.parts))
    have hsub : skewCellsL la (addBoxes μ.parts t) ⊆ skewCellsL la μ.parts := by
      intro u hu
      rw [mem_skew_q] at hu ⊢; rw [hD] at hu
      exact ⟨hu.1, hu.2.1, by omega⟩
    rw [← zero_ext_card_e la μ.parts (addBoxes μ.parts t) e hsub ?_, Fintype.card_subtype]
    · congr 1; ext π
      simp only [Finset.mem_inf, hS, mem_filter, mem_univ, true_and]
      constructor
      · intro hz u hu
        have hu2 := (mem_skew_q _ _ _).mp u.2
        rw [mem_skew_q, hD] at hu
        have hut : u.1.1 ∈ t := by
          by_contra hc
          simp only [hc, if_false, add_zero] at hu
          exact hu ⟨hu2.1, hu2.2.1, hu2.2.2⟩
        simp only [hut, if_true] at hu
        refine hz _ hut u (Prod.ext rfl ?_)
        simp only
        by_contra hc
        exact hu ⟨hu2.1, hu2.2.1, by omega⟩
      · intro hz i hi u hu
        apply hz u
        rw [mem_skew_q, hD, hu]
        simp only [hi, if_true]; omega
    · intro u v hu hv hrel
      rw [mem_skew_q] at hu hv ⊢
      refine ⟨hv.1, hv.2.1, ?_⟩
      rw [← hν] at hu ⊢
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; omega
      · by_cases hl : u.1 + 1 ≤ ν.len
        · have := gap_q ν 1 u.1 hl
          simp only [SP.part] at this; rw [h1]; omega
        · have := part_eq_zero_q ν (i := u.1 + 1) (by omega)
          simp only [SP.part] at this; rw [h1, this]; omega
  rw [← Finset.sum_filter_add_sum_filter_not (minRows la μ.parts).powerset (·.Nonempty)
    (fun t => (-1 : ℤ) ^ t.card * ((t.inf S).card : ℤ))] at hIE
  have hE : (minRows la μ.parts).powerset.filter (fun t => ¬ t.Nonempty) = {∅} := by
    ext t
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact empty_subset _, h⟩⟩
  rw [hE, sum_singleton, hL] at hIE
  simp only [card_empty, pow_zero, one_mul, Finset.inf_empty, Finset.top_eq_univ, card_univ] at hIE
  have hsum : ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * (Fintype.card (RPe la (addBoxes μ.parts A) e) : ℤ) =
      - ∑ t ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ t.card * ((t.inf S).card : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [hR t ht.1 ht.2]
    obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by have := ht.2.card_pos; omega⟩
    rw [hm]; simp [pow_succ]
  rw [hsum]
  push_cast at hIE ⊢
  linarith


theorem rpprec_multi_q (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - MvPowerSeries.monomial (dskew la μ.parts) 1) * Rt la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * Rt la (addBoxes μ.parts A) := by
  ext e
  have hneg : ∀ (m : ℕ) (f : MvPowerSeries ℕ ℚ),
      MvPowerSeries.coeff e ((-1) ^ m * f) = (-1) ^ m * MvPowerSeries.coeff e f := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih => intro f; rw [pow_succ, mul_assoc, ih, neg_one_mul, map_neg, pow_succ]; ring
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, map_sum]
  simp only [hneg, Rt_apply_q, one_mul]
  have := congrArg (Int.cast : ℤ → ℚ) (rpprec_count_e la μ h e)
  push_cast at this
  exact this

theorem Rt_self_q (la : SP) : Rt la la.parts = 1 := by
  classical
  have hE : IsEmpty (skewCellsL la la.parts) := ⟨fun u => by
    have h1 := u.2
    simp only [skewCellsL, SP.cells, mem_filter, mem_product, mem_range] at h1
    simp only [SP.part] at h1; omega⟩
  ext e
  rw [Rt_apply_q, MvPowerSeries.coeff_one]
  have hiff : ∀ π : skewCellsL la la.parts → Fin (∑ c ∈ e.support, e c + 1),
      (IsRPP la la.parts (fun u => (π u).val) ∧
        ∀ c, ∑ u ∈ univ.filter (fun u : skewCellsL la la.parts => u.1.2 = c), (π u).val = e c) ↔
      e = 0 := by
    intro π
    simp only [IsRPP, IsEmpty.forall_iff, and_self, true_and, univ_eq_empty, filter_empty, sum_empty]
    constructor
    · intro h; ext c; exact (h c).symm
    · intro h c; rw [h]; rfl
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
  by_cases hk : e = 0 <;> simp [hk]

/-! ### The hook product -/

/-- `t_c` in the field. -/
noncomputable def tf (c : ℕ) : TField := iotaT (MvPowerSeries.monomial (Finsupp.single c 1) 1)

theorem Zf_eq_prod (c : ℕ) : Zf c = ∏ c' ∈ range c, tf c' := by
  unfold Zf tf expOf; rw [← map_prod, prod_monomial_q]

theorem hk_eq_q (H : Finset (ℕ × ℕ)) :
    iotaT (MvPowerSeries.monomial (∑ v ∈ H, Finsupp.single v.2 1) 1) =
      ((H.val.map (fun v => v.2)).map tf).prod := by
  rw [← prod_monomial_q, map_prod, Multiset.map_map]; rfl

theorem prod_Ico_tf {a b : ℕ} (h : a ≤ b) : ∏ c ∈ Ico a b, tf c = Zf b * (Zf a)⁻¹ := by
  have hZ := Finset.prod_range_mul_prod_Ico tf h
  rw [← Zf_eq_prod, ← Zf_eq_prod] at hZ
  rw [← hZ, mul_comm (Zf a), mul_assoc, mul_inv_cancel₀ (Zf_ne_zero a), mul_one]

open Classical in
theorem hooks_Z (la : SP) :
    iotaT (∏ u ∈ SP.cells la,
      (1 - MvPowerSeries.monomial (∑ v ∈ SP.hookCells la u, Finsupp.single v.2 1) 1)) =
      FlamZ la := by
  rw [map_prod]
  simp only [map_sub, map_one, hk_eq_q]
  have hrhs : ∏ u ∈ SP.cells la, (1 - (((SP.hookCells la u).val.map (fun v => v.2)).map tf).prod) =
      ∏ i ∈ range la.len, ∏ t ∈ range (la.part i),
        (1 - (((SP.hookCells la (i, t)).val.map (fun v => v.2)).map tf).prod) := by
    unfold SP.cells
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext t
    have := la.part_le_sub_hr (Nat.zero_le i) (mem_range.mp hi)
    simp only [mem_filter, mem_range]
    omega
  rw [hrhs, FlamZ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← Finset.prod_filter_mul_prod_filter_not (range (la.part i))
    (fun t => la.len ≤ i + 1 + t)
    (fun t => 1 - (((SP.hookCells la (i, t)).val.map (fun v => v.2)).map tf).prod)]
  have hunb : ∏ t ∈ (range (la.part i)).filter (fun t => la.len ≤ i + 1 + t),
      (1 - (((SP.hookCells la (i, t)).val.map (fun v => v.2)).map tf).prod) =
      ∏ h ∈ la.unbentLens i, (1 - Zf (la.part i) * (Zf (la.part i - h))⁻¹) := by
    rw [← la.image_hookLenU hi, Finset.prod_image (la.hookLenU_injOn i)]
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [SP.unbentDom, mem_filter, mem_range] at ht
    rw [la.hook_contents_unbent hi ht.1 ht.2, la.hook_card_unbent hi ht.1 ht.2]
    have hle : la.part i - la.hookLenU i t ≤ la.part i := Nat.sub_le _ _
    rw [show ((Ico (la.part i - la.hookLenU i t) (la.part i)).val.map tf).prod =
      ∏ c ∈ Ico (la.part i - la.hookLenU i t) (la.part i), tf c from rfl, prod_Ico_tf hle]
  have hbent : ∏ t ∈ (range (la.part i)).filter (fun t => ¬ la.len ≤ i + 1 + t),
      (1 - (((SP.hookCells la (i, t)).val.map (fun v => v.2)).map tf).prod) =
      ∏ j ∈ Ioo i la.len, (1 - Zf (la.part i) * Zf (la.part j)) := by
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
      rw [la.hook_contents_bent ht.1 ht.2, Multiset.map_add, Multiset.prod_add,
        Zf_eq_prod, Zf_eq_prod]
      rfl
  have hfac : ∏ m ∈ range (la.part i), (1 - Zf (la.part i) * (Zf m)⁻¹) =
      (∏ h ∈ la.unbentLens i, (1 - Zf (la.part i) * (Zf (la.part i - h))⁻¹)) *
        ∏ k ∈ Ioo i la.len, (1 - Zf (la.part i) * (Zf (la.part k))⁻¹) := by
    have hrefl : ∏ m ∈ range (la.part i), (1 - Zf (la.part i) * (Zf m)⁻¹) =
        ∏ h ∈ Icc 1 (la.part i), (1 - Zf (la.part i) * (Zf (la.part i - h))⁻¹) := by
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
      (1 - Zf (la.part i) * Zf (la.part j)) / (1 - Zf (la.part i) * (Zf (la.part j))⁻¹)
      else 1) =
      ∏ j ∈ Ioo i la.len,
        (1 - Zf (la.part i) * Zf (la.part j)) / (1 - Zf (la.part i) * (Zf (la.part j))⁻¹) := by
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
  have hne : 1 - Zf (la.part i) * (Zf (la.part k))⁻¹ ≠ 0 := by
    intro h0
    have h1 : Zf (la.part i) = Zf (la.part k) := by
      have h2 : Zf (la.part i) * (Zf (la.part k))⁻¹ = 1 := by linear_combination -h0
      have h3 := congrArg (fun z => z * Zf (la.part k)) h2
      simp only [mul_assoc, inv_mul_cancel₀ (Zf_ne_zero _), mul_one, one_mul] at h3
      exact h3
    have := Zf_inj h1
    omega
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]

theorem expM_ne_zero_q (la μ : SP) (h : μ.Subset la)
    (T : Filling la.len μ.parts.length (fun i => μ.parts.get i)) (hT : T ∈ SP.SOOTL la μ.parts)
    (u : Cell μ.parts.length (fun i => μ.parts.get i)) : expM la u (T u) ≠ 0 := by
  obtain ⟨_, hw⟩ := soot_exponents_nonneg la μ h T hT
  have h1 := (hw u).1
  unfold wq at h1
  unfold expM
  intro h0
  cases hy : (T u).2
  · simp only [hy, Bool.false_eq_true, if_false] at h1 h0
    have := congrArg (fun e : ℕ →₀ ℕ => e (content u)) h0
    simp only [expOf_apply, mem_Ico, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [if_pos ⟨le_rfl, by omega⟩] at this
    exact one_ne_zero this
  · simp only [hy, if_true] at h0
    have hpos : 0 < Lof la (T u) := by
      unfold Lof
      exact la.toStrictPart.pos _ (by have := (T u).1.isLt; omega) (by omega)
    have := congrArg (fun e : ℕ →₀ ℕ => e 0) h0
    simp only [Finsupp.coe_add, Pi.add_apply, expOf_apply, mem_range, hpos, if_true,
      Finsupp.coe_zero, Pi.zero_apply] at this
    omega

theorem thm_qmulti_q (la μ : SP) (h : μ.Subset la) :
    Rt la μ.parts = Rt la [] * ∑ T ∈ SP.SOOTL la μ.parts,
      MvPowerSeries.monomial (PTexp la T) 1 * ∏ u, (1 - MvPowerSeries.monomial (expM la u (T u)) 1) ∧
    Rt la [] * ∏ u ∈ SP.cells la,
      (1 - MvPowerSeries.monomial (∑ v ∈ SP.hookCells la u, Finsupp.single v.2 1) 1) = 1 ∧
    ∀ T ∈ SP.SOOTL la μ.parts, ∀ u, expM la u (T u) ≠ 0 := by
  have hG : RecG la (fun ν : SP => iotaT (MvPowerSeries.monomial (dskew la ν.parts) 1))
      (fun l => iotaT (Rt la l)) := by
    intro ν hν hs
    have := congrArg iotaT (rpprec_multi_q la ν hν hs)
    simpa only [map_mul, map_sub, map_one, map_sum, map_pow, map_neg] using this
  have hH : RecG la (fun ν : SP => iotaT (MvPowerSeries.monomial (dskew la ν.parts) 1))
      (fun l => FZ la l) := fun ν hν hs => point_iii_Z la ν hν hs
  have key := recG_unique_q la _
    (fun ν hν hs => iotaT_monomial_ne_one (dskew_ne_zero_q la ν hν hs)) _ _ hG hH
  have hla : iotaT (Rt la la.parts) = 1 := by rw [Rt_self_q, map_one]
  have h0 : iotaT (Rt la []) * FZ la la.parts = 1 := by
    have := key SP.empty (empty_subset_q la)
    rw [hla, mul_one, show SP.empty.parts = [] from rfl, point_empty_Z] at this
    exact this
  refine ⟨?_, ?_, fun T hT u => expM_ne_zero_q la μ h T hT u⟩
  · apply iotaT_inj
    rw [map_mul, qmulti_rhs_q la μ h]
    have hm := key μ h
    rw [hla, mul_one] at hm
    rw [← hm, mul_left_comm, h0, mul_one]
  · apply iotaT_inj
    rw [map_mul, hooks_Z, ← point_ii_Z, h0, map_one]

/-- **Theorem (thm:qmulti).** -/
theorem thm_qmulti (la μ : SP) (h : μ.Subset la) :
    Rt la μ.parts = Rt la [] * ∑ T ∈ SP.SOOTL la μ.parts,
      MvPowerSeries.monomial (PTexp la T) 1 * ∏ u, (1 - MvPowerSeries.monomial (expM la u (T u)) 1) ∧
    Rt la [] * ∏ u ∈ SP.cells la,
      (1 - MvPowerSeries.monomial (∑ v ∈ SP.hookCells la u, Finsupp.single v.2 1) 1) = 1 ∧
    ∀ T ∈ SP.SOOTL la μ.parts, ∀ u, expM la u (T u) ≠ 0 :=
  thm_qmulti_q la μ h

end ShiftedOOF
