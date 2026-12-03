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

/-- `T` (a list tableau) lies in `SOOT(λ/l)`. -/
def InSOOT (la : SP) (l : List ℕ) (T : STab) : Prop :=
  ∃ hn : 0 < la.len, shapeOf T = l ∧ (∀ row ∈ T, ∀ e ∈ row, 1 ≤ e.1 ∧ e.1 ≤ la.len) ∧
    toFilling la.len hn l T ∈ SP.SOOTL la l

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

/-! ## Theorem 23 and its lemmas -/

/-- **Lemma (lem:inC1).** -/
theorem lem_inC1 (n : ℕ) (μ : SP) (S : OTab) (hS : IsUnprimedTab n μ.parts S) :
    IsC1 μ.parts (standardize (revComp n (readingWord S))) := by
  sorry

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
  sorry

/-- **Lemma (lem:rowsforced).** -/
theorem lem_rowsforced (la μ : SP) (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len)
    (hF : F ∈ EB la μ) (t : ℕ) (ht : t ≤ μ.len)
    (hw : ∀ i, 1 ≤ i → i ≤ t → wtL (arrayRows F) i = μ.part (i - 1)) :
    ∀ i, 1 ≤ i → i ≤ t → (arrayRows F).getD (i - 1) [] = List.replicate (μ.part (i - 1)) i := by
  sorry

/-- **Proposition (prop:soot1).** If `ℓ(μ) = n` and `λ_i = μ_i` for `i ≥ 2`, then `|SOOT| = 1`. -/
theorem prop_soot1 (la μ : SP) (h : μ.Subset la) (hlen : μ.len = la.len)
    (heq : ∀ i, 1 ≤ i → i < la.len → la.part i = μ.part i) :
    SP.sootCard la μ = 1 := by
  sorry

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

/-- **Lemma (lem:canon).** (a) diagonal cells are first occurrences; (b) counting by canonical
  forms: `|SOOT| = ∑_{T canonical} 2^{f(T)}`. -/
theorem lem_canon (la μ : SP) (h : μ.Subset la) :
    (∀ T, InMSTP la.len μ.parts T → ∀ e ∈ cellsOf T, e.1.1 = e.1.2 →
      ∀ f ∈ cellsOf T, f.2.1 = e.2.1 →
        readPos ((cellsOf T).map (·.1)) e.1 ≤ readPos ((cellsOf T).map (·.1)) f.1) ∧
    (∃ C : Finset STab, (∀ T ∈ C, InSOOT la μ.parts T ∧ IsCanonical T) ∧
      (∀ T, InSOOT la μ.parts T → IsCanonical T → T ∈ C) ∧
      SP.sootCard la μ = ∑ T ∈ C, 2 ^ fOff T) := by
  sorry

/-- **Lemma (lem:evacinv).** `E` maps canonical `MST_P(μ, n)` to itself, reverses the weight,
  and is an involution. Proof in the note uses Haiman [Prop. 8.7, Cor. 6.3, Cor. 5.5,
  pp. 198–199] (cited). -/
theorem lem_evacinv (n : ℕ) (μ : SP) (T : STab) (hT : InMSTP n μ.parts T) (hc : IsCanonical T) :
    InMSTP n μ.parts (shiftedEvac n T) ∧ IsCanonical (shiftedEvac n T) ∧
      (∀ k, 1 ≤ k → k ≤ n → wtL (absRows (shiftedEvac n T)) k = wtL (absRows T) (n + 1 - k)) ∧
      shiftedEvac n (shiftedEvac n T) = T := by
  sorry

/-- **Lemma (lem:hook).** The first row of `E(S)` has at most `λ_{n+1-k}` entries `≤ k`. -/
theorem lem_hook (la μ : SP) (h : μ.Subset la)
    (F : Cell μ.parts.length (fun i => μ.parts.get i) → Fin la.len) (hF : F ∈ EB la μ)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ la.len) :
    (((shiftedEvac la.len (unprimedSTab (arrayRows F))).getD 0 []).filter
      fun e => decide (e.1 ≤ k)).length ≤ la.part (la.len - k) := by
  sorry

/-- **Theorem (thm:evac).** -/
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
      (EB la μ).card ≤ C.card ∧
      (SP.sootCard la μ : ℤ) - (EB la μ).card =
        ∑ T ∈ C, ((2 : ℤ) ^ fOff T - 1) +
          (C.filter fun T => ¬ ∃ F ∈ EB la μ, unprimedSTab (arrayRows F) = shiftedEvac la.len T).card) := by
  sorry

end ShiftedOOF
