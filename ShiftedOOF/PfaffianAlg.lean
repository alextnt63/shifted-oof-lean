import ShiftedOOF.Basic

set_option linter.style.header false

/-!
# Algebra for the Pfaffian theorem

The minor-summation identity behind Stembridge's theorem, for the first-row-expansion `pf`:
with `s(x,y) = sign(y - x)` and `ε(g) = ∏_{i<j} s(g_i, g_j)`,
`Pf[∑_{x,y} s(x,y) r_a(x) r_b(y)]_{a,b ∈ l} = ∑_g ε(g) ∏_t r_{l_t}(g_t)` for `l` of even length.
-/

namespace ShiftedOOF

open Finset

/-- `s(a, b) = sign(b - a)`. -/
def sgn_pf (a b : ℕ) : ℤ := if a < b then 1 else if b < a then -1 else 0

lemma sgn_pf_swap (a b : ℕ) : sgn_pf b a = - sgn_pf a b := by
  unfold sgn_pf; split_ifs <;> omega

lemma sgn_pf_self (a : ℕ) : sgn_pf a a = 0 := by simp [sgn_pf]

lemma sgn_pf_of_lt {a b : ℕ} (h : a < b) : sgn_pf a b = 1 := by simp [sgn_pf, h]

/-- `ε(g) = ∏_{i<j} s(g_i, g_j)`. -/
def eps_pf : List ℕ → ℤ
  | [] => 1
  | x :: g => (g.map (sgn_pf x)).prod * eps_pf g

lemma eps_pf_swap (a b : ℕ) (v : List ℕ) : ∀ u : List ℕ,
    eps_pf (u ++ a :: b :: v) = - eps_pf (u ++ b :: a :: v) := by
  intro u
  induction u with
  | nil =>
    simp only [List.nil_append, eps_pf, List.map_cons, List.prod_cons, sgn_pf_swap b a]
    ring
  | cons x u ih =>
    simp only [List.cons_append, eps_pf, ih]
    have : ((u ++ a :: b :: v).map (sgn_pf x)).prod =
        ((u ++ b :: a :: v).map (sgn_pf x)).prod := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
    rw [this]; ring

/-- Auxiliary sum `∑_j (-1)^j s(x, g_j) ε(u ++ g \ g_j)`, by recursion. -/
def LL_pf (x : ℕ) : List ℕ → List ℕ → ℤ
  | _, [] => 0
  | u, y :: h => sgn_pf x y * eps_pf (u ++ h) - LL_pf x (u ++ [y]) h

lemma LL_pf_prefix_swap (x a b : ℕ) : ∀ (v u w : List ℕ),
    LL_pf x (u ++ a :: b :: w) v = - LL_pf x (u ++ b :: a :: w) v := by
  intro v
  induction v with
  | nil => intro u w; simp [LL_pf]
  | cons y h ih =>
    intro u w
    simp only [LL_pf]
    have e1 : u ++ a :: b :: w ++ h = u ++ a :: b :: (w ++ h) := by simp
    have e2 : u ++ b :: a :: w ++ h = u ++ b :: a :: (w ++ h) := by simp
    have e3 : u ++ a :: b :: w ++ [y] = u ++ a :: b :: (w ++ [y]) := by simp
    have e4 : u ++ b :: a :: w ++ [y] = u ++ b :: a :: (w ++ [y]) := by simp
    rw [e1, e2, e3, e4, eps_pf_swap, ih]
    ring

lemma LL_pf_swap (x a b : ℕ) (q : List ℕ) : ∀ (p u : List ℕ),
    LL_pf x u (p ++ a :: b :: q) = - LL_pf x u (p ++ b :: a :: q)
  | [], u => by
      simp only [List.nil_append, LL_pf]
      have h1 := LL_pf_prefix_swap x a b q u []
      have e1 : u ++ [a] ++ [b] = u ++ [a, b] := by simp
      have e2 : u ++ [b] ++ [a] = u ++ [b, a] := by simp
      have e3 : u ++ [a] ++ q = u ++ a :: q := by simp
      have e4 : u ++ [b] ++ q = u ++ b :: q := by simp
      rw [e1, e2, e3, e4, h1]
      ring
  | y :: p, u => by
      simp only [List.cons_append, LL_pf]
      rw [LL_pf_swap x a b q p (u ++ [y])]
      have e1 : u ++ (p ++ a :: b :: q) = (u ++ p) ++ a :: b :: q := by simp
      have e2 : u ++ (p ++ b :: a :: q) = (u ++ p) ++ b :: a :: q := by simp
      rw [e1, e2, eps_pf_swap]
      ring

/-- Number of inversions. -/
def inv_pf : List ℕ → ℕ
  | [] => 0
  | x :: g => g.countP (· < x) + inv_pf g

lemma inv_pf_swap {a b : ℕ} (hab : b < a) (q : List ℕ) : ∀ p : List ℕ,
    inv_pf (p ++ b :: a :: q) < inv_pf (p ++ a :: b :: q)
  | [] => by
      simp only [List.nil_append, inv_pf, List.countP_cons]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  | y :: p => by
      simp only [List.cons_append, inv_pf]
      have := inv_pf_swap hab q p
      have hc : (p ++ b :: a :: q).countP (· < y) = (p ++ a :: b :: q).countP (· < y) := by
        simp only [List.countP_append, List.countP_cons]; omega
      omega

lemma exists_descent_pf : ∀ g : List ℕ, ¬ g.IsChain (· < ·) →
    ∃ p a b q, g = p ++ a :: b :: q ∧ b ≤ a
  | [] => by simp
  | [_] => by simp
  | y :: z :: h => by
      intro hg
      rw [List.isChain_cons_cons] at hg
      by_cases hyz : y < z
      · obtain ⟨p, a, b, q, he, hb⟩ := exists_descent_pf (z :: h) (fun h' => hg ⟨hyz, h'⟩)
        exact ⟨y :: p, a, b, q, by simp [he], hb⟩
      · exact ⟨[], y, z, h, rfl, by omega⟩

/-- `B(g) = ∑_j (-1)^j s(x, g_j)`. -/
def BB_pf (x : ℕ) : List ℕ → ℤ
  | [] => 0
  | y :: h => sgn_pf x y - BB_pf x h

lemma prod_sgn_of_lt_pf {x : ℕ} : ∀ h : List ℕ, (∀ z ∈ h, x < z) → (h.map (sgn_pf x)).prod = 1
  | [], _ => rfl
  | z :: h, hz => by
      simp only [List.map_cons, List.prod_cons]
      rw [sgn_pf_of_lt (hz z (by simp)), prod_sgn_of_lt_pf h (fun z' hz' => hz z' (by simp [hz']))]
      simp

lemma BB_pf_sorted (x : ℕ) : ∀ g : List ℕ, g.Pairwise (· < ·) →
    BB_pf x g + (if g.length % 2 = 0 then 1 else 0) = (g.map (sgn_pf x)).prod
  | [], _ => by simp [BB_pf]
  | y :: h, hg => by
      rw [List.pairwise_cons] at hg
      have ih := BB_pf_sorted x h hg.2
      simp only [BB_pf, List.length_cons, List.map_cons, List.prod_cons]
      rcases Nat.lt_or_ge y x with hxy | hxy
      · have : sgn_pf x y = -1 := by simp [sgn_pf]; omega
        rw [this]
        split_ifs at ih ⊢ <;> omega
      · have hp : (h.map (sgn_pf x)).prod = 1 :=
          prod_sgn_of_lt_pf h (fun z hz => lt_of_le_of_lt hxy (hg.1 z hz))
        rw [hp] at ih ⊢
        split_ifs at ih ⊢ <;> omega

lemma eps_pf_sorted : ∀ g : List ℕ, g.Pairwise (· < ·) → eps_pf g = 1
  | [], _ => rfl
  | y :: h, hg => by
      rw [List.pairwise_cons] at hg
      simp only [eps_pf, eps_pf_sorted h hg.2, prod_sgn_of_lt_pf h hg.1]
      rfl

lemma LL_pf_sorted (x : ℕ) : ∀ (g u : List ℕ), (u ++ g).Pairwise (· < ·) → LL_pf x u g = BB_pf x g
  | [], _, _ => rfl
  | y :: h, u, hg => by
      simp only [LL_pf, BB_pf]
      have h1 : (u ++ h).Pairwise (· < ·) :=
        hg.sublist (List.Sublist.append_left (List.sublist_cons_self y h) u)
      have h2 : (u ++ [y] ++ h).Pairwise (· < ·) := by simpa using hg
      rw [eps_pf_sorted _ h1, LL_pf_sorted x h (u ++ [y]) h2]
      ring

/-- The key sign identity `(*)`: for `g` of odd length,
  `∑_j (-1)^j s(x, g_j) ε(g \ g_j) = ε(x :: g)`. -/
theorem LL_pf_eq (x : ℕ) : ∀ (k : ℕ) (g : List ℕ), inv_pf g = k → g.length % 2 = 1 →
    LL_pf x [] g = eps_pf (x :: g) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g hk hodd
    by_cases hs : g.IsChain (· < ·)
    · have hp : g.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hs
      rw [LL_pf_sorted x g [] (by simpa using hp), eps_pf, eps_pf_sorted g hp]
      have := BB_pf_sorted x g hp
      have hne : ¬ (g.length % 2 = 0) := by omega
      simp only [hne, ite_false, add_zero] at this
      omega
    · obtain ⟨p, a, b, q, rfl, hba⟩ := exists_descent_pf g hs
      have hL := LL_pf_swap x a b q p []
      have hE : eps_pf (x :: (p ++ a :: b :: q)) = - eps_pf (x :: (p ++ b :: a :: q)) :=
        eps_pf_swap a b q (x :: p)
      rcases Nat.lt_or_ge b a with hlt | hge
      · have := ih _ (hk ▸ inv_pf_swap hlt q p) (p ++ b :: a :: q) rfl (by simpa using hodd)
        rw [hL, hE, this]
      · obtain rfl : a = b := le_antisymm hge hba
        omega


/-! ### `(*)` in tuple form -/

lemma LL_pf_eq_sum (x : ℕ) : ∀ (g u : List ℕ), LL_pf x u g =
    ∑ j ∈ range g.length, (-1) ^ j * sgn_pf x (g.getD j 0) * eps_pf (u ++ g.eraseIdx j)
  | [], _ => by simp [LL_pf]
  | y :: h, u => by
      rw [LL_pf, LL_pf_eq_sum x h (u ++ [y]), List.length_cons, sum_range_succ']
      simp only [pow_zero, one_mul, List.getD_cons_zero, List.eraseIdx_cons_zero,
        List.getD_cons_succ, List.eraseIdx_cons_succ, pow_succ]
      rw [sub_eq_neg_add, ← sum_neg_distrib]
      congr 1
      apply sum_congr rfl; intro j _; simp

lemma ofFn_succAbove_pf {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) (j : Fin (m + 1)) :
    List.ofFn (fun t => g (j.succAbove t)) = (List.ofFn g).eraseIdx j := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by have := j.2; simp; omega)]; simp
  · intro t h1 h2
    simp only [List.getElem_ofFn, List.getElem_eraseIdx]
    simp only [List.length_ofFn] at h1
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl

lemma eq_ofFn_getD_pf (L : List ℕ) {m : ℕ} (hL : L.length = m) :
    L = List.ofFn (fun i : Fin m => L.getD i 0) := by
  apply List.ext_getElem
  · simp [hL]
  · intro t h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

lemma eraseIdx_getD_pf (L : List ℕ) {m : ℕ} (hL : L.length = m + 1) (j : Fin (m + 1))
    (t : Fin m) : (L.eraseIdx j).getD t 0 = L.getD (j.succAbove t) 0 := by
  conv_lhs => rw [eq_ofFn_getD_pf L hL, ← ofFn_succAbove_pf]
  simp [List.getD_eq_getElem?_getD]

/-- `(*)` for tuples. -/
theorem star_pf {m : ℕ} (hm : m % 2 = 0) (x : ℕ) (g : Fin (m + 1) → ℕ) :
    ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * sgn_pf x (g j) *
      eps_pf (List.ofFn fun t => g (j.succAbove t)) = eps_pf (x :: List.ofFn g) := by
  rw [← LL_pf_eq x _ (List.ofFn g) rfl (by simp; omega), LL_pf_eq_sum,
    List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [ofFn_succAbove_pf, List.getD_eq_getElem _ _ (by have := j.2; simp; omega), List.getElem_ofFn]
  simp

lemma eps_pf_append_single (x : ℕ) : ∀ L : List ℕ,
    eps_pf (L ++ [x]) = eps_pf L * (L.map fun y => sgn_pf y x).prod
  | [] => by simp [eps_pf]
  | y :: L => by
      simp only [List.cons_append, eps_pf, eps_pf_append_single x L, List.map_append,
        List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.map_cons]
      ring

/-! ### `ε` under permutations (via the Vandermonde determinant) -/

lemma eps_pf_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ),
    eps_pf (List.ofFn f) = ∏ i : Fin k, ∏ j ∈ Ioi i, sgn_pf (f i) (f j)
  | 0, f => by simp [eps_pf]
  | k + 1, f => by
      rw [List.ofFn_succ, eps_pf, eps_pf_ofFn, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, Fin.prod_Ioi_succ]

lemma sgn_pf_eq_sign (a b : ℕ) : sgn_pf a b = Int.sign ((b : ℤ) - a) := by
  unfold sgn_pf
  split_ifs with h1 h2
  · rw [Int.sign_eq_one_of_pos (by omega)]
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [show (b : ℤ) - a = 0 by omega]; rfl

lemma int_sign_prod_pf {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    Int.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Int.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Int.sign_mul, ih]

lemma eps_pf_vandermonde {k : ℕ} (f : Fin k → ℕ) :
    eps_pf (List.ofFn f) = Int.sign (Matrix.det (Matrix.vandermonde fun i => (f i : ℤ))) := by
  rw [Matrix.det_vandermonde, int_sign_prod_pf, eps_pf_ofFn]
  apply prod_congr rfl; intro i _
  rw [int_sign_prod_pf]
  apply prod_congr rfl; intro j _
  exact sgn_pf_eq_sign _ _

theorem eps_pf_perm {k : ℕ} (f : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    eps_pf (List.ofFn (f ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * eps_pf (List.ofFn f) := by
  rw [eps_pf_vandermonde, eps_pf_vandermonde]
  have : Matrix.vandermonde (fun i => ((f ∘ σ) i : ℤ)) =
      (Matrix.vandermonde fun i => (f i : ℤ)).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  rw [this, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp

theorem eps_pf_swap_tuple {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    eps_pf (List.ofFn (f ∘ Equiv.swap i j)) = - eps_pf (List.ofFn f) := by
  rw [eps_pf_perm, Equiv.Perm.sign_swap hij]; simp

theorem eps_pf_eq_zero {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) (h : f i = f j) :
    eps_pf (List.ofFn f) = 0 := by
  have h1 := eps_pf_swap_tuple f hij
  have h2 : f ∘ Equiv.swap i j = f := by
    funext t
    simp only [Function.comp_apply]
    rcases eq_or_ne t i with rfl | hti
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne t j with rfl | htj
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hti htj]
  rw [h2] at h1
  omega

theorem eps_pf_strictMono {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f) :
    eps_pf (List.ofFn f) = 1 := by
  apply eps_pf_sorted
  rw [List.pairwise_ofFn]
  intro i j hij; exact hf hij

/-! ### The minor-summation identity for `pf` -/

section Minor

variable {R : Type*} [CommRing R]

/-- `Q(a, b) = ∑_{x,y} s(x,y) r_a(x) r_b(y)`. -/
def Qf_pf (N : ℕ) (r : ℕ → Fin N → R) (a b : ℕ) : R :=
  ∑ x : Fin N, ∑ y : Fin N, (sgn_pf x y : R) * r a x * r b y

/-- `G(l) = ∑_g ε(g) ∏_t r_{l_t}(g_t)`. -/
def Gf_pf (N : ℕ) (r : ℕ → Fin N → R) (l : List ℕ) : R :=
  ∑ g : Fin l.length → Fin N, (eps_pf (List.ofFn fun t => (g t : ℕ)) : R) *
    ∏ t, r (l.get t) (g t)

lemma Gf_pf_len (N : ℕ) (r : ℕ → Fin N → R) (l : List ℕ) {k : ℕ} (hk : l.length = k) :
    Gf_pf N r l = ∑ g : Fin k → Fin N, (eps_pf (List.ofFn fun t => (g t : ℕ)) : R) *
      ∏ t : Fin k, r (l.getD t 0) (g t) := by
  subst hk
  unfold Gf_pf
  apply sum_congr rfl; intro g _
  congr 1
  apply prod_congr rfl; intro t _
  simp [List.getD_eq_getElem?_getD]

lemma pf_cons_cons_pf (A : ℕ → ℕ → R) (a b : ℕ) (rest : List ℕ) :
    pf A (a :: b :: rest) = ∑ j : Fin (b :: rest).length,
      (-1) ^ (j : ℕ) * A a ((b :: rest).get j) * pf A ((b :: rest).eraseIdx j) := by
  rw [pf]

theorem pf_Qf_pf (N : ℕ) (r : ℕ → Fin N → R) :
    ∀ (k : ℕ) (l : List ℕ), l.length = k → k % 2 = 0 → pf (Qf_pf N r) l = Gf_pf N r l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l hl hk
  match l with
  | [] => simp [pf, Gf_pf, eps_pf]
  | [a] => simp at hl; omega
  | a :: b :: rest =>
    have hl'len : (b :: rest).length = rest.length + 1 := rfl
    have hm : rest.length % 2 = 0 := by simp at hl; omega
    rw [pf_cons_cons_pf]
    have hin : ∀ j : Fin (rest.length + 1), pf (Qf_pf N r) ((b :: rest).eraseIdx j) =
        ∑ h : Fin rest.length → Fin N, (eps_pf (List.ofFn fun t => (h t : ℕ)) : R) *
          ∏ t : Fin rest.length, r ((b :: rest).getD (j.succAbove t) 0) (h t) := by
      intro j
      have hlen : ((b :: rest).eraseIdx j).length = rest.length := by
        rw [List.length_eraseIdx_of_lt (by have := j.2; simp; omega)]; rfl
      rw [ih rest.length (by simp at hl; omega) _ hlen hm, Gf_pf_len N r _ hlen]
      apply sum_congr rfl; intro h _
      congr 1
      apply prod_congr rfl; intro t _
      rw [eraseIdx_getD_pf _ hl'len]
    have hR : ∀ (x : Fin N) (g : Fin (rest.length + 1) → Fin N),
        (eps_pf (List.ofFn fun t => ((Fin.cons x g : Fin (rest.length + 2) → Fin N) t : ℕ)) : R) *
          ∏ t : Fin (rest.length + 2), r ((a :: b :: rest).getD t 0)
            ((Fin.cons x g : Fin (rest.length + 2) → Fin N) t) =
        ∑ j : Fin (rest.length + 1), (-1) ^ (j : ℕ) * (sgn_pf x (g j) : R) *
          (eps_pf (List.ofFn fun t => (g (j.succAbove t) : ℕ)) : R) *
          (r a x * ∏ t : Fin (rest.length + 1), r ((b :: rest).getD t 0) (g t)) := by
      intro x g
      rw [List.ofFn_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, Fin.val_zero]
      rw [← sum_mul, ← star_pf hm x (fun t => (g t : ℕ))]
      push_cast
      ring
    rw [Gf_pf_len N r (a :: b :: rest) (k := rest.length + 2) rfl]
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    simp_rw [hR]
    change ∑ j : Fin (rest.length + 1), _ = _
    simp_rw [hin]
    -- both sides as sums over x, j, g
    have hL : ∀ j : Fin (rest.length + 1),
        (-1) ^ (j : ℕ) * Qf_pf N r a ((b :: rest).get j) *
          ∑ h : Fin rest.length → Fin N, (eps_pf (List.ofFn fun t => (h t : ℕ)) : R) *
            ∏ t : Fin rest.length, r ((b :: rest).getD (j.succAbove t) 0) (h t) =
        ∑ x : Fin N, ∑ g : Fin (rest.length + 1) → Fin N,
          (-1) ^ (j : ℕ) * (sgn_pf x (g j) : R) *
            (eps_pf (List.ofFn fun t => (g (j.succAbove t) : ℕ)) : R) *
            (r a x * ∏ t : Fin (rest.length + 1), r ((b :: rest).getD t 0) (g t)) := by
      intro j
      unfold Qf_pf
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_comm, ← (Fin.insertNthEquiv (fun _ => Fin N) j).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl; intro y _
      apply sum_congr rfl; intro h _
      simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      rw [Fin.prod_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [List.getD_eq_getElem _ _ (by have := j.2; simp; omega)]
      simp only [List.get_eq_getElem]
      ring
    simp_rw [hL]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_comm]

end Minor

end ShiftedOOF
