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

theorem thm_q_collapse_q (la μ : SP) (h : μ.Subset la) :
    ∑ T ∈ SP.MSTPL la.len μ.parts,
        LaurentPolynomial.T (pq la T) * ∏ u, (1 - LaurentPolynomial.T (wq la u (T u))) =
      (∑ T ∈ SP.SOOTL la μ.parts,
        LaurentPolynomial.T (pq la T) * ∏ u, (1 - LaurentPolynomial.T (wq la u (T u))) :
          LaurentPolynomial ℚ) := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro T hT hnot
  simp only [SP.MSTPL, MSTP, mem_filter, mem_univ, true_and] at hT
  simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and, not_and] at hnot
  have h0 := prod_factor_eq_zero la.toStrictPart T hT (hnot hT)
  obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp h0
  have hpos := la.toStrictPart.pos (T.r u) (by simp only [Filling.r]; omega)
    (by simp only [Filling.r]; omega)
  have hw : wq la u (T u) = 0 := by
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
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [hw]; simp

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
  thm_q_collapse_q la μ h

/-- **Theorem (thm:q)** (shifted `q`-Okounkov–Olshanski formula):
  `rpp_{λ/μ} = rpp_λ · ∑_{T ∈ SOOT} q^{p(T)} ∏_u (1 - q^{w(u,T(u))})`. -/
theorem thm_q (la μ : SP) (h : μ.Subset la) : rppL la μ.parts = rppL la [] * qRHS la μ := by
  sorry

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

/-- **Corollary** after Theorem (thm:q): (a) `rpp_{λ/μ} / rpp_λ = F(λ, μ)`;
  (b) `rpp_λ^{-1} = F(λ, λ)` (product formula). Stated in Laurent series. -/
theorem cor_q (la μ : SP) (h : μ.Subset la) :
    (HahnSeries.ofPowerSeries ℤ ℚ (rppL la μ.parts) =
        HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (Fpt la μ.parts : LaurentSeries ℚ)) ∧
      HahnSeries.ofPowerSeries ℤ ℚ (rppL la []) * (FlamFormula la : LaurentSeries ℚ) = 1 := by
  sorry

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
