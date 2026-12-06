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

open Classical in
/-- **Lemma (collapse).** -/
theorem lem_collapse {R : Type*} [CommRing R] (T : Filling n ℓ μf) (hT : IsMSTP T)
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
          (1 - ω u x)) := by
  sorry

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

/-- **Lemma (Kchev).** `K`-Chevalley rule (known: BCMP, Sugimoto; direct proof in the note). -/
theorem lem_Kchev (μ : SP) (hμ : μ.len ≤ n) :
    (∏ i, (1 + (kβ (n := n)) * kx i)) * GPt (kβ (n := n)) kx (kb (n := n)) μ.parts =
      (∏ i ∈ range μ.len, (1 + (kβ (n := n)) * kb (μ.part i + 1)))⁻¹ *
        ∑ A ∈ (addRows n μ.parts).powerset, (kβ (n := n)) ^ A.card * GPt (kβ (n := n)) kx (kb (n := n)) (addBoxes μ.parts A) := by
  sorry

/-! ## The point evaluation `F(λ, ν)` -/

/-- `q` in `ℚ(q)`. -/
noncomputable def qq : RatFunc ℚ := RatFunc.X

/-- `b'_1 = 0`, `b'_{c+1} = 1 - q^{-c}`. -/
noncomputable def bq (k : ℕ) : RatFunc ℚ := if k ≤ 1 then 0 else 1 - (qq ^ (k - 1))⁻¹

/-- `x_a = 1 - q^{λ_a}`. -/
noncomputable def xq (la : SP) (a : Fin la.len) : RatFunc ℚ := 1 - qq ^ la.part a

/-- `F(λ, ν) = GP_ν(1 - q^{λ_1}, …, 1 - q^{λ_n} | b')` with `β = -1`. -/
noncomputable def Fpt (la : SP) (ν : List ℕ) : RatFunc ℚ := GPt (-1) (xq la) bq ν

/-- **Lemma (GBvalue).** Proof uses Ikeda–Naruse [IN13, Thm 9.1] (cited) and `lem_collapse`. -/
theorem lem_GBvalue (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts, qq ^ pq la T * ∏ u, (1 - qq ^ wq la u (T u)) = Fpt la μ.parts := by
  sorry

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

/-- **Lemma (point).** -/
theorem lem_point (la : SP) :
    (∀ ν : SP, ν.len ≤ la.len → ¬ ν.Subset la → Fpt la ν.parts = 0) ∧ Fpt la [] = 1 ∧
    Fpt la la.parts = FlamFormula la ∧
    (∀ μ : SP, μ.Subset la → μ.size < la.size →
      (1 - qq ^ (la.size - μ.size)) * Fpt la μ.parts =
        ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
          (-1) ^ (A.card - 1) * Fpt la (addBoxes μ.parts A)) := by
  sorry

/-- **Lemma (rpprec).** Proof: Naruse–Okada [NO, proof of Thm 5.2] (argument reproduced). -/
theorem lem_rpprec (la μ : SP) (h : μ.Subset la) (hs : μ.size < la.size) :
    (1 - X ^ (la.size - μ.size)) * rppL la μ.parts =
      ∑ A ∈ (minRows la μ.parts).powerset.filter (·.Nonempty),
        (-1) ^ (A.card - 1) * rppL la (addBoxes μ.parts A) := by
  sorry

/-! ## Proof of Theorem (thm:q) and of the corollary -/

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

/-- **Theorem (thm:qmulti).** -/
theorem thm_qmulti (la μ : SP) (h : μ.Subset la) :
    Rt la μ.parts = Rt la [] * ∑ T ∈ SP.SOOTL la μ.parts,
      MvPowerSeries.monomial (PTexp la T) 1 * ∏ u, (1 - MvPowerSeries.monomial (expM la u (T u)) 1) ∧
    Rt la [] * ∏ u ∈ SP.cells la,
      (1 - MvPowerSeries.monomial (∑ v ∈ SP.hookCells la u, Finsupp.single v.2 1) 1) = 1 ∧
    ∀ T ∈ SP.SOOTL la μ.parts, ∀ u, expM la u (T u) ≠ 0 := by
  sorry

end ShiftedOOF
