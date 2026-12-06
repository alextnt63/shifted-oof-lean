import ShiftedOOF.ClosedFormula

set_option linter.style.header false

/-!
# Staircases: Schröder numbers, polynomiality, vanishing

Proposition 18 (Schröder), Theorem 19 (staircases are polynomial), the explicit
polynomials, Proposition 20 (vanishing one step below the range).
-/

namespace ShiftedOOF

open Finset Polynomial

/-- `S(p,q → n,k)`: number of `E/N/D` lattice paths from `(p,q)` to `(n,k)` weakly below
  `y = x` (`0` if `q > p`). Defined by the first-step decomposition of such paths. -/
def schr (n k : ℕ) (p q : ℕ) : ℕ :=
  if h₁ : q > p ∨ p > n ∨ q > k then 0
  else if h₂ : p = n ∧ q = k then 1
  else schr n k (p + 1) q + schr n k p (q + 1) + schr n k (p + 1) (q + 1)
termination_by (n + 1 - p) + (k + 1 - q)
decreasing_by all_goals omega

/-- `M(e, v, d) = (e+v+d)! / (e! v! d!)`, and `0` if an argument is negative. -/
def Mult (e v d : ℤ) : ℤ :=
  if e < 0 ∨ v < 0 ∨ d < 0 then 0 else
    ((e + v + d).toNat.factorial / (e.toNat.factorial * v.toNat.factorial * d.toNat.factorial) : ℕ)

/-! ### Multinomial Pascal rule -/

theorem Mult_nat (e v d : ℕ) :
    (Mult e v d : ℚ) = ((e + v + d).factorial : ℚ) / (e.factorial * v.factorial * d.factorial) := by
  have hdvd : e.factorial * v.factorial * d.factorial ∣ (e + v + d).factorial := by
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add e v
    have h2 := Nat.factorial_mul_factorial_dvd_factorial_add (e + v) d
    exact (Nat.mul_dvd_mul_right h1 _).trans h2
  have hne : ¬ ((e : ℤ) < 0 ∨ (v : ℤ) < 0 ∨ (d : ℤ) < 0) := by omega
  simp only [Mult, hne, if_false]
  have : ((e : ℤ) + v + d).toNat = e + v + d := by omega
  simp only [this, Int.toNat_natCast]
  rw [Int.cast_natCast, Nat.cast_div hdvd (by positivity)]
  push_cast; ring

theorem Mult_neg {e v d : ℤ} (h : e < 0 ∨ v < 0 ∨ d < 0) : Mult e v d = 0 := by
  simp [Mult, h]

/-- `M(e,v,d) · e = M(e-1,v,d) · (e+v+d)` for `e, v, d ≥ 0`. -/
theorem Mult_pred_mul (e v d : ℕ) :
    (Mult ((e : ℤ) - 1) v d : ℚ) * (e + v + d) = Mult e v d * e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h0 : Mult (((0 : ℕ) : ℤ) - 1) v d = 0 := Mult_neg (Or.inl (by norm_num))
    rw [h0]; simp
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have : ((e' + 1 : ℕ) : ℤ) - 1 = (e' : ℤ) := by push_cast; ring
    rw [this, Mult_nat, Mult_nat]
    rw [show e' + 1 + v + d = (e' + v + d) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    field_simp
    push_cast; ring

theorem Mult_pascal (e v d : ℤ) (h : ¬ (e = 0 ∧ v = 0 ∧ d = 0)) :
    Mult e v d = Mult (e - 1) v d + Mult e (v - 1) d + Mult e v (d - 1) := by
  rcases lt_or_ge e 0 with he | he
  · rw [Mult_neg (Or.inl he), Mult_neg (Or.inl (by omega)), Mult_neg (Or.inl he),
      Mult_neg (Or.inl he)]; simp
  rcases lt_or_ge v 0 with hv | hv
  · rw [Mult_neg (Or.inr (Or.inl hv)), Mult_neg (Or.inr (Or.inl hv)),
      Mult_neg (Or.inr (Or.inl (by omega))), Mult_neg (Or.inr (Or.inl hv))]; simp
  rcases lt_or_ge d 0 with hd | hd
  · rw [Mult_neg (Or.inr (Or.inr hd)), Mult_neg (Or.inr (Or.inr hd)),
      Mult_neg (Or.inr (Or.inr hd)), Mult_neg (Or.inr (Or.inr (by omega)))]; simp
  lift e to ℕ using he
  lift v to ℕ using hv
  lift d to ℕ using hd
  have hs : (0 : ℚ) < e + v + d := by
    have : 0 < e + v + d := by omega
    exact_mod_cast this
  have h1 := Mult_pred_mul e v d
  have h2 : (Mult (e : ℤ) ((v : ℤ) - 1) d : ℚ) * (e + v + d) = Mult e v d * v := by
    have := Mult_pred_mul v e d
    have e1 : ∀ a b c : ℤ, Mult a b c = Mult b a c := by
      intro a b c; unfold Mult
      rw [show b + a + c = a + b + c by ring]
      congr 1
      · simp only [or_comm, or_left_comm]
      · rw [Nat.mul_comm b.toNat.factorial]
    rw [e1, e1 (e : ℤ) (v : ℤ)]
    convert this using 2; push_cast; ring
  have h3 : (Mult (e : ℤ) v ((d : ℤ) - 1) : ℚ) * (e + v + d) = Mult e v d * d := by
    have := Mult_pred_mul d v e
    have e1 : ∀ a b c : ℤ, Mult a b c = Mult c b a := by
      intro a b c; unfold Mult
      rw [show c + b + a = a + b + c by ring]
      congr 1
      · simp only [or_comm, or_left_comm, or_assoc]
      · rw [Nat.mul_comm (c.toNat.factorial * b.toNat.factorial), Nat.mul_comm c.toNat.factorial,
          Nat.mul_assoc]
    rw [e1, e1 (e : ℤ)]
    convert this using 2; push_cast; ring
  have key : ((Mult e v d : ℤ) : ℚ) * (e + v + d) =
      ((Mult ((e : ℤ) - 1) v d + Mult e ((v : ℤ) - 1) d + Mult e v ((d : ℤ) - 1) : ℤ) : ℚ) *
        (e + v + d) := by
    push_cast; linarith
  exact_mod_cast mul_right_cancel₀ hs.ne' key

/-- `∑_{d < n+k+2} M(n-x-d, k-y-d, d)`: paths from `(x,y)` to `(n,k)` with no constraint. -/
def Gpaths (n k : ℕ) (x y : ℤ) : ℤ :=
  ∑ d ∈ range (n + k + 2), Mult ((n : ℤ) - x - d) ((k : ℤ) - y - d) d

theorem Gpaths_pascal (n k : ℕ) (x y : ℤ) (hx : -1 ≤ x) (hxy : ¬ (x = n ∧ y = k)) :
    Gpaths n k x y = Gpaths n k (x + 1) y + Gpaths n k x (y + 1) + Gpaths n k (x + 1) (y + 1) := by
  unfold Gpaths
  have hterm : ∀ d ∈ range (n + k + 2),
      Mult ((n : ℤ) - x - d) ((k : ℤ) - y - d) d =
        Mult ((n : ℤ) - (x + 1) - d) ((k : ℤ) - y - d) d +
          Mult ((n : ℤ) - x - d) ((k : ℤ) - (y + 1) - d) d +
            Mult ((n : ℤ) - x - d) ((k : ℤ) - y - d) ((d : ℤ) - 1) := by
    intro d _
    rw [Mult_pascal]
    · ring_nf
    · intro ⟨h1, h2, h3⟩
      apply hxy; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [show n + k + 2 = (n + k + 1) + 1 by ring]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ]
  have h0 : Mult ((n : ℤ) - x - ((0 : ℕ) : ℤ)) ((k : ℤ) - y - ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) - 1) = 0 :=
    Mult_neg (Or.inr (Or.inr (by norm_num)))
  have htop : Mult ((n : ℤ) - (x + 1) - ((n + k + 1 : ℕ) : ℤ)) ((k : ℤ) - (y + 1) - ((n + k + 1 : ℕ) : ℤ))
      ((n + k + 1 : ℕ) : ℤ) = 0 := Mult_neg (Or.inl (by push_cast; omega))
  rw [h0, htop, add_zero, add_zero]
  apply Finset.sum_congr rfl
  intro d _
  congr 1 <;> push_cast <;> ring

theorem Gpaths_eq_zero_left (n k : ℕ) (x y : ℤ) (h : (n : ℤ) < x ∨ (k : ℤ) < y) :
    Gpaths n k x y = 0 := by
  unfold Gpaths
  apply Finset.sum_eq_zero
  intro d _
  apply Mult_neg
  omega

theorem Gpaths_self (n k : ℕ) : Gpaths n k n k = 1 := by
  unfold Gpaths
  rw [Finset.sum_eq_single 0]
  · simp [Mult]
  · intro d _ hd
    apply Mult_neg; left; omega
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem schr_eq_aux (n k : ℕ) (hkn : k ≤ n) : ∀ N, ∀ p q : ℕ, (n + 1 - p) + (k + 1 - q) = N →
    q ≤ p + 1 → (schr n k p q : ℤ) = Gpaths n k p q - Gpaths n k ((q : ℤ) - 1) ((p : ℤ) + 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p q hN hqp
  rw [schr]
  by_cases h₁ : q > p ∨ p > n ∨ q > k
  · rw [dif_pos h₁]
    push_cast
    rcases Nat.lt_or_ge p q with h | h
    · have : q = p + 1 := by omega
      subst this
      push_cast; ring_nf
    · rw [Gpaths_eq_zero_left, Gpaths_eq_zero_left] <;> omega
  rw [dif_neg h₁]
  by_cases h₂ : p = n ∧ q = k
  · rw [dif_pos h₂]
    obtain ⟨rfl, rfl⟩ := h₂
    rw [Gpaths_self, Gpaths_eq_zero_left] <;> [simp; omega]
  rw [dif_neg h₂]
  push_cast
  rw [ih _ (by omega) (p + 1) q rfl (by omega), ih _ (by omega) p (q + 1) rfl (by omega),
    ih _ (by omega) (p + 1) (q + 1) rfl (by omega)]
  rw [Gpaths_pascal n k p q (by omega) (by omega),
    Gpaths_pascal n k ((q : ℤ) - 1) ((p : ℤ) + 1) (by omega) (by omega)]
  push_cast
  ring_nf

/-- **Proposition 18 (c).** Reflection formula. -/
theorem prop_schroder_c (p q n k : ℕ) (hqp : q ≤ p) (hpn : p ≤ n) (hqk : q ≤ k) (hkn : k ≤ n) :
    (schr n k p q : ℤ) = ∑ d ∈ range (n + k + 2),
      (Mult ((n : ℤ) - p - d) ((k : ℤ) - q - d) d -
        Mult ((n : ℤ) - q + 1 - d) ((k : ℤ) - p - 1 - d) d) := by
  rw [schr_eq_aux n k hkn _ p q rfl (by omega), Finset.sum_sub_distrib]
  unfold Gpaths
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  congr 1 <;> ring

open Classical in
/-- `c_μ(j)`: tableaux in `SOOT(δ_{μ_1-1+j}/μ)` using each letter `μ_1, …, μ_1-1+j`. -/
noncomputable def cmu (μ : SP) (j : ℕ) : ℕ :=
  ((SP.SOOTL (SP.staircase (μ.part 0 - 1 + j)) μ.parts).filter fun T =>
    ∀ k, μ.part 0 ≤ k → k ≤ μ.part 0 - 1 + j → ∃ u, T.absv u = k).card

/-! ### Relabelling letters by an order-preserving map -/

section Relab
variable {ℓ : ℕ} {sh : Fin ℓ → ℕ}

/-- Replace each (0-based) letter index `x` by `ψ x`, keeping marks. -/
def relab {n n' : ℕ} (T : Filling n ℓ sh) (ψ : ℕ → ℕ) (h : ∀ u, ψ (T u).1.val < n') :
    Filling n' ℓ sh :=
  fun u => (⟨ψ (T u).1.val, h u⟩, (T u).2)

theorem code_succ_le_iff (x y : ℕ) (p q : Bool) :
    code (x + 1) p ≤ code (y + 1) q ↔ x < y ∨ (x = y ∧ (p = true ∨ q = false)) := by
  cases p <;> cases q <;> simp [code] <;> omega

theorem isMSTP_transfer {n n' : ℕ} (T : Filling n ℓ sh) (T' : Filling n' ℓ sh)
    (hpr : ∀ u, (T' u).2 = (T u).2)
    (hlt : ∀ u v, (T' u).1.val < (T' v).1.val ↔ (T u).1.val < (T v).1.val)
    (heq : ∀ u v, (T' u).1.val = (T' v).1.val ↔ (T u).1.val = (T v).1.val)
    (hT : IsMSTP T) : IsMSTP T' := by
  have hcd : ∀ u v, T'.cd u ≤ T'.cd v ↔ T.cd u ≤ T.cd v := by
    intro u v
    simp only [Filling.cd, Filling.absv, Filling.pr]
    rw [code_succ_le_iff, code_succ_le_iff, hlt, heq, hpr, hpr]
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

theorem isMSTP_relab {n n' : ℕ} (T : Filling n ℓ sh) (ψ : ℕ → ℕ) (h : ∀ u, ψ (T u).1.val < n')
    (U : Set ℕ) (hU : ∀ u, (T u).1.val ∈ U) (hψ : StrictMonoOn ψ U) (hT : IsMSTP T) :
    IsMSTP (relab T ψ h) := by
  refine isMSTP_transfer T (relab T ψ h) (fun u => rfl) ?_ ?_ hT
  · intro u v; exact hψ.lt_iff_lt (hU u) (hU v)
  · intro u v; exact hψ.injOn.eq_iff (hU u) (hU v)

end Relab

/-! ### Staircase facts -/

theorem staircase_len (m : ℕ) : (SP.staircase m).len = m := by
  simp [SP.len, SP.staircase]

theorem staircase_part (m k : ℕ) (hk : k < m) : (SP.staircase m).part k = m - k := by
  simp only [SP.part, SP.staircase, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by simpa using hk)]
  simp only [List.length_range']
  rw [List.getElem?_range' (by omega)]
  simp
  omega

section
variable {ℓ : ℕ} {sh : Fin ℓ → ℕ}

theorem lam_r_staircase (m : ℕ) (T : Filling (SP.staircase m).len ℓ sh) (u : Cell ℓ sh) :
    (SP.staircase m).toStrictPart.lam (T.r u) = (T u).1.val + 1 := by
  have h1 := (T u).1.isLt
  have hl := staircase_len m
  simp only [SP.toStrictPart, Filling.r]
  rw [staircase_part m _ (by omega)]
  omega
end

theorem mem_soot_staircase (m : ℕ) (l : List ℕ)
    (T : Filling (SP.staircase m).len l.length (fun i => l.get i)) :
    T ∈ SP.SOOTL (SP.staircase m) l ↔ IsMSTP T ∧ ∀ u, content u ≤ (T u).1.val := by
  classical
  constructor
  · intro hT
    refine ⟨?_, fun u => ?_⟩
    · have := Finset.mem_of_mem_filter _ hT
      simpa [MSTP] using this
    · have := soot_all_cells _ l T hT u
      rw [lam_r_staircase] at this
      omega
  · rintro ⟨hM, hc⟩
    simp only [SP.SOOTL, SOOT, MSTP, mem_filter, mem_univ, true_and]
    refine ⟨hM, fun u _ => ?_⟩
    rw [lam_r_staircase]
    have := hc u
    omega

theorem content_lt_part0 (μ : SP) (u : Cell μ.parts.length (fun i => μ.parts.get i)) :
    content u < μ.part 0 := by
  obtain ⟨⟨i, hi⟩, ⟨t, ht⟩⟩ := u
  have hgap := strict_gap μ.parts μ.strict (k := 0) (i := i) (by omega) hi
  rw [getD_eq_get' _ i hi] at hgap
  have : t < μ.parts.get ⟨i, hi⟩ := ht
  simp only [content, SP.part]
  omega

/-! ### Proposition 18 (a), (b): the one-row count as a Schröder path count

`2 R_a(λ)` is the weighted count `Gw` of flagged sequences (Corollary 15). For a truncated
staircase its peeling recursion `Gw_succ` is the first-step recursion of `schr` after the path
reversal `(x, y) ↦ (C - y, C - x)`, which is read off the reflection formula (c). -/

theorem schr_col_fu (N k q : ℕ) (hkN : k ≤ N) (hq : q ≤ N) : ∀ j, k + 1 - q = j →
    schr N k N q = if q ≤ k then 1 else 0 := by
  intro j
  induction j generalizing q with
  | zero =>
    intro hj
    rw [schr, dif_pos (by omega)]; simp; omega
  | succ j ih =>
    intro hj
    rw [schr, dif_neg (by omega)]
    by_cases h2 : N = N ∧ q = k
    · rw [dif_pos h2]; simp [h2.2]
    rw [dif_neg h2]
    have e1 : schr N k (N + 1) q = 0 := by rw [schr, dif_pos (by omega)]
    have e2 : schr N k (N + 1) (q + 1) = 0 := by rw [schr, dif_pos (by omega)]
    rw [e1, e2]
    by_cases hqN : q + 1 ≤ N
    · rw [ih (q + 1) hqN (by omega)]
      simp [show q + 1 ≤ k by omega, show q ≤ k by omega]
    · rw [schr, dif_pos (by omega)]
      simp; omega

theorem schr_row_fu (N k p : ℕ) : ∀ j, N + 1 - p = j →
    schr N k p k = if k ≤ p ∧ p ≤ N then 1 else 0 := by
  intro j
  induction j generalizing p with
  | zero =>
    intro hj
    rw [schr, dif_pos (by omega)]; simp; omega
  | succ j ih =>
    intro hj
    rw [schr]
    by_cases h1 : k > p ∨ p > N ∨ k > k
    · rw [dif_pos h1]; simp; omega
    rw [dif_neg h1]
    by_cases h2 : p = N ∧ k = k
    · rw [dif_pos h2]; simp; omega
    rw [dif_neg h2]
    have e1 : schr N k p (k + 1) = 0 := by rw [schr, dif_pos (by omega)]
    have e2 : schr N k (p + 1) (k + 1) = 0 := by rw [schr, dif_pos (by omega)]
    rw [e1, e2, ih (p + 1) (by omega), if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]

theorem schr_above_fu (n k : ℕ) (hnk : n < k) : ∀ N, ∀ p q : ℕ, (n + 1 - p) + (k + 1 - q) = N →
    schr n k p q = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p q hN
  rw [schr]
  by_cases h₁ : q > p ∨ p > n ∨ q > k
  · rw [dif_pos h₁]
  rw [dif_neg h₁, dif_neg (by omega)]
  rw [ih _ (by omega) (p + 1) q rfl, ih _ (by omega) p (q + 1) rfl, ih _ (by omega) (p + 1) (q + 1) rfl]

theorem sum_range_trunc_fu (f : ℕ → ℤ) (K N : ℕ) (hKN : K ≤ N) (hf : ∀ d, K ≤ d → f d = 0) :
    ∑ d ∈ range N, f d = ∑ d ∈ range K, f d := by
  symm
  apply Finset.sum_subset (range_subset_range.2 hKN)
  intro d _ hd
  exact hf d (by simpa using hd)

theorem Mult_swap_fu (a b c : ℤ) : Mult a b c = Mult b a c := by
  unfold Mult
  rw [show b + a + c = a + b + c by ring]
  congr 1
  · simp only [or_comm, or_left_comm]
  · rw [Nat.mul_comm b.toNat.factorial]

/-- Path reversal `(x,y) ↦ (C-y, C-x)`. -/
theorem schr_symm_fu (p q n k C : ℕ) (hqp : q ≤ p) (hpn : p ≤ n) (hqk : q ≤ k) (hkn : k ≤ n)
    (hC : n ≤ C) : schr n k p q = schr (C - q) (C - p) (C - k) (C - n) := by
  have h1 := prop_schroder_c p q n k hqp hpn hqk hkn
  have h2 := prop_schroder_c (C - k) (C - n) (C - q) (C - p) (by omega) (by omega) (by omega)
    (by omega)
  rw [Nat.cast_sub (show q ≤ C by omega), Nat.cast_sub (show k ≤ C by omega), Nat.cast_sub hC,
    Nat.cast_sub (show p ≤ C by omega)] at h2
  have : (schr n k p q : ℤ) = schr (C - q) (C - p) (C - k) (C - n) := by
    rw [h1, h2, sum_range_trunc_fu _ (k - q + 1) (n + k + 2) (by omega),
      sum_range_trunc_fu _ (k - q + 1) (C - q + (C - p) + 2) (by omega)]
    · apply sum_congr rfl
      intro d _
      rw [Mult_swap_fu ((n : ℤ) - p - d)]
      ring_nf
    · intro d hd
      rw [Mult_neg (by omega), Mult_neg (by omega)]; simp
    · intro d hd
      rw [Mult_neg (by omega), Mult_neg (by omega)]; simp
  exact_mod_cast this

theorem truncStair_len_fu (m s : ℕ) (hs : s ≤ m) : (SP.truncStaircase m s).len = s := by
  simp [SP.truncStaircase, SP.trunc, SP.len, SP.staircase]; omega

theorem truncStair_part_fu (m s k : ℕ) (hk : k < s) (hs : s ≤ m) :
    (SP.truncStaircase m s).part k = m - k := by
  have := staircase_part m k (by omega)
  simp only [SP.truncStaircase, SP.trunc, SP.part] at this ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD]
  exact this

theorem truncStair_f_fu (m s t : ℕ) (hs : s ≤ m) :
    (SP.truncStaircase m s).f t = min s (m - t) := by
  unfold SP.f
  rw [truncStair_len_fu m s hs]
  have : (range s).filter (fun k => t < (SP.truncStaircase m s).part k) = range (min s (m - t)) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; rw [truncStair_part_fu m s k h1 hs] at h2; omega
    · intro h; refine ⟨by omega, ?_⟩; rw [truncStair_part_fu m s k (by omega) hs]; omega
  rw [this, card_range]

theorem Gw_trunc_fu (m s B : ℕ) (F : ℕ → ℕ) (hs : s ≤ m)
    (hF : ∀ t, t ≤ m → F t = min s (m - t)) (hB : s < B) :
    ∀ n, n ≤ m + 1 → ∀ c, c ≤ s + 1 →
      OneRow.Gw B F n c = (schr (m + 1) (s + 1) (m + 1 - n) c : ℤ) - schr m (s + 1) (m + 1 - n) c := by
  intro n
  induction n with
  | zero =>
    intro _ c hc
    rw [OneRow.Gw_zero, Nat.sub_zero, schr_col_fu (m + 1) (s + 1) c (by omega) (by omega) _ rfl,
      if_pos hc]
    rw [schr, dif_pos (by omega)]
    simp
  | succ n ih =>
    intro hn
    have hFn : F n < B := by rw [hF n (by omega)]; omega
    suffices H : ∀ j c, s + 1 - c = j → c ≤ s + 1 → OneRow.Gw B F (n + 1) c =
        (schr (m + 1) (s + 1) (m + 1 - (n + 1)) c : ℤ) - schr m (s + 1) (m + 1 - (n + 1)) c by
      intro c hc; exact H _ c rfl hc
    intro j
    induction j with
    | zero =>
      intro c hj hc
      have : c = s + 1 := by omega
      subst this
      rw [OneRow.Gw_empty B F n (s + 1) (by rw [hF n (by omega)]; omega)]
      rw [schr_row_fu (m + 1) (s + 1) _ _ rfl, schr_row_fu m (s + 1) _ _ rfl]
      by_cases h : s + 1 ≤ m + 1 - (n + 1)
      · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]; simp
      · rw [if_neg (by omega), if_neg (by omega)]; simp
    | succ j ihj =>
      intro c hj hc
      by_cases hcp : c ≤ m - n
      · rw [OneRow.Gw_succ B F n c hFn, ihj (c + 1) (by omega) (by omega),
          if_pos (by rw [hF n (by omega)]; omega), ih (by omega) c hc, ih (by omega) (c + 1) (by omega)]
        have e : m + 1 - n = m + 1 - (n + 1) + 1 := by omega
        rw [e]
        have e1 : schr (m + 1) (s + 1) (m + 1 - (n + 1)) c =
            schr (m + 1) (s + 1) (m + 1 - (n + 1) + 1) c + schr (m + 1) (s + 1) (m + 1 - (n + 1)) (c + 1) +
              schr (m + 1) (s + 1) (m + 1 - (n + 1) + 1) (c + 1) := by
          rw [schr, dif_neg (by omega), dif_neg (by omega)]
        have e2 : schr m (s + 1) (m + 1 - (n + 1)) c =
            schr m (s + 1) (m + 1 - (n + 1) + 1) c + schr m (s + 1) (m + 1 - (n + 1)) (c + 1) +
              schr m (s + 1) (m + 1 - (n + 1) + 1) (c + 1) := by
          rw [schr, dif_neg (by omega), dif_neg (by omega)]
        rw [e1, e2]
        push_cast; ring
      · rw [OneRow.Gw_empty B F n c (by rw [hF n (by omega)]; omega)]
        rw [schr, dif_pos (by omega), schr, dif_pos (by omega)]
        simp

theorem twoR_eq_Gw_fu (la : SP) (a : ℕ) (ha : 1 ≤ a) :
    2 * (SP.R la a : ℤ) = OneRow.Gw (∑ t : Fin a, la.conj (t + 1) + 1)
      (fun t => if h : t < a then la.conj (t + 1) else 0) a 1 := by
  rw [cor_onerow la a ha, ← thm_onerow a (fun i => la.conj (i + 1)) (fun i j hij => by
    simp only [SP.conj, Nat.add_sub_cancel]; exact SP.f_anti la hij), OneRow.Wflag_eq_Gw]

/-- **Proposition 18 (b).** Truncated staircases. -/
theorem prop_schroder_b (m a s : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m) :
    (2 * SP.R (SP.truncStaircase m s) a : ℤ) = schr m a (m - s) 0 - schr m a (m - s) 1 := by
  rw [twoR_eq_Gw_fu _ a ha]
  set B := ∑ t : Fin a, (SP.truncStaircase m s).conj (t + 1) + 1
  have hB : s < B := by
    have h1 : (SP.truncStaircase m s).conj (0 + 1) ≤ ∑ t : Fin a, (SP.truncStaircase m s).conj (t + 1) :=
      Finset.single_le_sum (f := fun t : Fin a => (SP.truncStaircase m s).conj (t.val + 1))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨0, by omega⟩)
    have h0 : (SP.truncStaircase m s).conj (0 + 1) = s := by
      simp [SP.conj, truncStair_f_fu m s 0 hsm]; omega
    omega
  rw [OneRow.Gw_congr B _ (fun t => min s (m - t)) a 1 (fun t ht => by
      simp only [dif_pos ht, SP.conj, Nat.add_sub_cancel, truncStair_f_fu m s t hsm]),
    Gw_trunc_fu m s B _ hsm (fun t _ => rfl) hB a (by omega) 1 (by omega)]
  have k1 := schr_symm_fu (m - s) 0 m a (m + 1) (by omega) (by omega) (by omega) ham (by omega)
  rw [show m + 1 - 0 = m + 1 by omega, show m + 1 - (m - s) = s + 1 by omega,
    show m + 1 - m = 1 by omega] at k1
  rw [k1]
  congr 1
  rcases Nat.lt_or_ge s m with hlt | hge
  · have k2 := schr_symm_fu (m - s) 1 m a (m + 1) (by omega) (by omega) (by omega) ham (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 - (m - s) = s + 1 by omega,
      show m + 1 - m = 1 by omega] at k2
    rw [k2]
  · have : s = m := by omega
    subst this
    rw [schr_above_fu s (s + 1) (by omega) _ _ _ rfl, Nat.sub_self, schr, dif_pos (by omega)]


theorem schr_term_fu (m a d : ℕ) (hda : d ≤ a) (ham : a ≤ m) :
    ((Mult ((m : ℤ) - d) ((a : ℤ) - d) d - Mult ((m : ℤ) + 1 - d) ((a : ℤ) - 1 - d) d : ℤ) : ℚ) =
      ((m : ℚ) - a + 1) * ((m + a - d).factorial : ℚ) /
        ((d.factorial : ℚ) * (m + 1 - d).factorial * (a - d).factorial) := by
  obtain ⟨x, rfl⟩ : ∃ x, m = d + x := ⟨m - d, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, a = d + y := ⟨a - d, by omega⟩
  rw [show d + x + (d + y) - d = x + y + d by omega, show d + x + 1 - d = x + 1 by omega,
    show d + y - d = y by omega]
  rw [show ((d + x : ℕ) : ℤ) - d = ((x : ℕ) : ℤ) by push_cast; ring,
    show ((d + y : ℕ) : ℤ) - d = ((y : ℕ) : ℤ) by push_cast; ring,
    show ((d + x : ℕ) : ℤ) + 1 - d = ((x + 1 : ℕ) : ℤ) by push_cast; ring]
  have hx : ((d + x : ℕ) : ℚ) - ((d + y : ℕ) : ℚ) + 1 = (x : ℚ) + 1 - y := by push_cast; ring
  rw [hx]
  rcases y with _ | y
  · rw [Mult_neg (e := ((x + 1 : ℕ) : ℤ)) (v := ((d + 0 : ℕ) : ℤ) - 1 - d) (d := (d : ℤ))
      (by push_cast; omega)]
    rw [sub_zero, Mult_nat, Nat.factorial_succ x]
    push_cast
    field_simp <;> ring
  · rw [show ((d + (y + 1) : ℕ) : ℤ) - 1 - d = ((y : ℕ) : ℤ) by push_cast; ring]
    rw [Int.cast_sub, Mult_nat, Mult_nat,
      show x + (y + 1) + d = x + 1 + y + d by ring, Nat.factorial_succ x, Nat.factorial_succ y]
    push_cast
    field_simp <;> ring

theorem schr_closed1_fu (m a : ℕ) (ham : a ≤ m) :
    (schr m a 0 0 : ℚ) = (m - a + 1 : ℚ) * ∑ d ∈ range (a + 1),
      ((m + a - d).factorial : ℚ) / ((d.factorial : ℚ) * (m + 1 - d).factorial * (a - d).factorial) := by
  have h := prop_schroder_c 0 0 m a le_rfl (Nat.zero_le _) (Nat.zero_le _) ham
  rw [sum_range_trunc_fu _ (a + 1) _ (by omega)] at h
  · have h' : (schr m a 0 0 : ℚ) = ((schr m a 0 0 : ℤ) : ℚ) := by norm_cast
    rw [h', h, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd' : d ≤ a := by simp at hd; omega
    simp only [Nat.cast_zero, sub_zero]
    rw [← mul_div_assoc, ← schr_term_fu m a d hd' ham]
  · intro d hd
    rw [Mult_neg (by push_cast; omega), Mult_neg (by push_cast; omega)]; simp

theorem schr_closed2_fu (m a : ℕ) (ham : a ≤ m) :
    (m - a + 1 : ℚ) * ∑ d ∈ range (a + 1),
      ((m + a - d).factorial : ℚ) / ((d.factorial : ℚ) * (m + 1 - d).factorial * (a - d).factorial) =
    (m - a + 1 : ℚ) / (m + 1) * ∑ j ∈ range (a + 1), ((m + 1).choose (a - j) : ℚ) * (m + j).choose j := by
  have hr := Finset.sum_range_reflect
    (fun d => ((m + 1).choose d : ℚ) * (m + a - d).choose (a - d)) (a + 1)
  have hs : ∑ j ∈ range (a + 1), ((m + 1).choose (a - j) : ℚ) * (m + j).choose j =
      ∑ j ∈ range (a + 1), ((m + 1).choose (a + 1 - 1 - j) : ℚ) *
        (m + a - (a + 1 - 1 - j)).choose (a - (a + 1 - 1 - j)) := by
    apply sum_congr rfl
    intro j hj
    have : j ≤ a := by simp at hj; omega
    rw [show a + 1 - 1 - j = a - j by omega, show m + a - (a - j) = m + j by omega,
      show a - (a - j) = j by omega]
  rw [hs, hr, mul_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hda : d ≤ a := by simp at hd; omega
  rw [Nat.cast_choose ℚ (show d ≤ m + 1 by omega), Nat.cast_choose ℚ (show a - d ≤ m + a - d by omega),
    show m + a - d - (a - d) = m by omega, Nat.factorial_succ m]
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem staircase_trunc_self_fu (m : ℕ) : SP.truncStaircase m m = SP.staircase m := by
  apply SP.ext
  simp [SP.truncStaircase, SP.trunc, SP.staircase]

/-- **Proposition 18 (a).** `2 R_a(δ_m) = S(0,0 → m,a)` and its two closed forms. -/
theorem prop_schroder_a (m a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    2 * SP.R (SP.staircase m) a = schr m a 0 0 ∧
      (2 * SP.R (SP.staircase m) a : ℚ) = (m - a + 1 : ℚ) * ∑ d ∈ range (a + 1),
        ((m + a - d).factorial : ℚ) / ((d.factorial : ℚ) * (m + 1 - d).factorial * (a - d).factorial) ∧
      (2 * SP.R (SP.staircase m) a : ℚ) = (m - a + 1 : ℚ) / (m + 1) * ∑ j ∈ range (a + 1),
        ((m + 1).choose (a - j) : ℚ) * (m + j).choose j := by
  have hb := prop_schroder_b m a m ha ham (by omega) le_rfl
  have e : schr m a 0 1 = 0 := by rw [schr, dif_pos (by omega)]
  rw [staircase_trunc_self_fu, Nat.sub_self, e] at hb
  have h1 : 2 * SP.R (SP.staircase m) a = schr m a 0 0 := by simp at hb; omega
  have h2 : (2 * SP.R (SP.staircase m) a : ℚ) = schr m a 0 0 := by exact_mod_cast h1
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, schr_closed1_fu m a ham]
  · rw [h2, schr_closed1_fu m a ham, schr_closed2_fu m a ham]


/-! ### The large-letter set and the two relabellings -/

section Big
variable {n ℓ : ℕ} {sh : Fin ℓ → ℕ}

/-- The large letter indices (`≥ b`, 0-based) used by `T`. -/
def bigSet (b : ℕ) (T : Filling n ℓ sh) : Finset ℕ :=
  (univ.image fun u => (T u).1.val).filter (b ≤ ·)

theorem mem_bigSet {b : ℕ} {T : Filling n ℓ sh} {x : ℕ} :
    x ∈ bigSet b T ↔ b ≤ x ∧ ∃ u, (T u).1.val = x := by
  simp [bigSet, and_comm]

theorem bigSet_card_le (b : ℕ) (T : Filling n ℓ sh) : (bigSet b T).card ≤ ∑ i, sh i := by
  calc (bigSet b T).card ≤ (univ.image fun u => (T u).1.val).card := card_filter_le _ _
    _ ≤ (univ : Finset (Cell ℓ sh)).card := card_image_le
    _ = ∑ i, sh i := by simp [Fintype.card_sigma]
end Big

/-- Forward relabelling: small letters fixed, the elements of `A` sent to `b, b+1, …`. -/
noncomputable def psiA (b : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ :=
  if x < b then x else if hx : x ∈ A then b + ((A.orderIsoOfFin rfl).symm ⟨x, hx⟩).val else b

/-- Backward relabelling: `b + i ↦` the `i`-th element of `A`. -/
noncomputable def phiA (b : ℕ) (A : Finset ℕ) (y : ℕ) : ℕ :=
  if y < b then y else if hy : y - b < A.card then A.orderEmbOfFin rfl ⟨y - b, hy⟩ else b

section PsiPhi
variable (b : ℕ) (A : Finset ℕ) (hAb : ∀ x ∈ A, b ≤ x)
include hAb

theorem symm_orderEmb (i : Fin A.card) :
    (A.orderIsoOfFin rfl).symm ⟨A.orderEmbOfFin rfl i, A.orderEmbOfFin_mem rfl i⟩ = i := by
  rw [OrderIso.symm_apply_eq]
  ext
  simp [Finset.coe_orderIsoOfFin_apply]

theorem orderEmb_symm (x : ℕ) (hx : x ∈ A) :
    A.orderEmbOfFin rfl ((A.orderIsoOfFin rfl).symm ⟨x, hx⟩) = x := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem psiA_phiA (y : ℕ) (hy : y < b + A.card) : psiA b A (phiA b A y) = y := by
  unfold phiA
  by_cases h : y < b
  · simp [h, psiA]
  · have h' : y - b < A.card := by omega
    simp only [h, if_false, h', dif_pos]
    have hm := A.orderEmbOfFin_mem rfl ⟨y - b, h'⟩
    have hb := hAb _ hm
    unfold psiA
    rw [if_neg (by omega), dif_pos hm, symm_orderEmb b A hAb]
    simp; omega

theorem phiA_psiA (x : ℕ) (hx : x < b ∨ x ∈ A) : phiA b A (psiA b A x) = x := by
  unfold psiA
  by_cases h : x < b
  · simp [h, phiA]
  · have hxA : x ∈ A := hx.resolve_left h
    simp only [h, if_false, dif_pos hxA]
    unfold phiA
    have hi := ((A.orderIsoOfFin rfl).symm ⟨x, hxA⟩).isLt
    rw [if_neg (by omega), dif_pos (by omega)]
    have : (⟨b + ((A.orderIsoOfFin rfl).symm ⟨x, hxA⟩).val - b, by omega⟩ : Fin A.card) =
        (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩ := by ext; simp
    rw [this, orderEmb_symm b A hAb]

theorem psiA_lt (x : ℕ) (hx : x < b ∨ x ∈ A) : psiA b A x < b + A.card := by
  unfold psiA
  by_cases h : x < b
  · simp [h]; omega
  · have hxA : x ∈ A := hx.resolve_left h
    simp only [h, if_false, dif_pos hxA]
    have := ((A.orderIsoOfFin rfl).symm ⟨x, hxA⟩).isLt
    omega

theorem psiA_ge (x : ℕ) (hx : b ≤ x) : b ≤ psiA b A x := by
  unfold psiA
  rw [if_neg (by omega)]
  split <;> omega

theorem psiA_small (x : ℕ) (hx : x < b) : psiA b A x = x := by simp [psiA, hx]

theorem phiA_small (y : ℕ) (hy : y < b) : phiA b A y = y := by simp [phiA, hy]

theorem phiA_mem (y : ℕ) (hy : b ≤ y) (hy' : y < b + A.card) : phiA b A y ∈ A := by
  unfold phiA
  rw [if_neg (by omega), dif_pos (by omega)]
  exact A.orderEmbOfFin_mem rfl _

theorem phiA_ge (y : ℕ) (hy : b ≤ y) : b ≤ phiA b A y := by
  unfold phiA
  rw [if_neg (by omega)]
  split
  · exact hAb _ (A.orderEmbOfFin_mem rfl _)
  · exact le_rfl

theorem psiA_strictMonoOn : StrictMonoOn (psiA b A) {x | x < b ∨ x ∈ A} := by
  intro x hx y hy hxy
  by_cases hyb : y < b
  · rw [psiA_small b A hAb x (by omega), psiA_small b A hAb y hyb]; exact hxy
  have hyA : y ∈ A := hy.resolve_left hyb
  by_cases hxb : x < b
  · rw [psiA_small b A hAb x hxb]
    exact lt_of_lt_of_le hxb (psiA_ge b A hAb y (by omega))
  have hxA : x ∈ A := (show x < b ∨ x ∈ A from hx).resolve_left hxb
  unfold psiA
  simp only [hxb, hyb, if_false, dif_pos hxA, dif_pos hyA, add_lt_add_iff_left, Fin.val_fin_lt]
  exact (A.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hxA⟩ : A) < ⟨y, hyA⟩ from hxy)

theorem phiA_strictMonoOn : StrictMonoOn (phiA b A) {y | y < b + A.card} := by
  intro x hx y hy hxy
  simp only [Set.mem_setOf_eq] at hx hy
  by_cases hyb : y < b
  · rw [phiA_small b A hAb x (by omega), phiA_small b A hAb y hyb]; exact hxy
  by_cases hxb : x < b
  · rw [phiA_small b A hAb x hxb]
    exact lt_of_lt_of_le hxb (phiA_ge b A hAb y (by omega))
  unfold phiA
  rw [if_neg hxb, if_neg hyb, dif_pos (by omega), dif_pos (by omega)]
  apply (A.orderEmbOfFin rfl).strictMono
  show x - b < y - b
  omega

end PsiPhi

/-! ### The fibre bijection -/

theorem stair_fiber_card (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) (A : Finset ℕ)
    (hA : A ⊆ Ico (μ.part 0 - 1) m) :
    ((SP.SOOTL (SP.staircase m) μ.parts).filter fun T => bigSet (μ.part 0 - 1) T = A).card =
      cmu μ A.card := by
  classical
  set b := μ.part 0 - 1 with hb
  have ha : 0 < μ.part 0 := by
    have : 0 < μ.parts.length := hμ
    simp only [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
      Option.getD_some]
    exact μ.pos _ (List.getElem_mem this)
  have hAb : ∀ x ∈ A, b ≤ x := fun x hx => (mem_Ico.1 (hA hx)).1
  have hAm : ∀ x ∈ A, x < m := fun x hx => (mem_Ico.1 (hA hx)).2
  have hlm := staircase_len m
  have hlj := staircase_len (μ.part 0 - 1 + A.card)
  -- values of a fibre element are small or in `A`
  have hval : ∀ T ∈ (SP.SOOTL (SP.staircase m) μ.parts).filter
      (fun T => bigSet b T = A), ∀ u, (T u).1.val < b ∨ (T u).1.val ∈ A := by
    intro T hT u
    rw [mem_filter] at hT
    by_cases h : (T u).1.val < b
    · exact Or.inl h
    · right; rw [← hT.2, mem_bigSet]; exact ⟨by omega, u, rfl⟩
  unfold cmu
  refine Finset.card_bij'
    (fun T hT => relab (n' := (SP.staircase (μ.part 0 - 1 + A.card)).len) T (psiA b A)
      (fun u => by rw [hlj]; exact psiA_lt b A hAb _ (hval T hT u)))
    (fun S hS => relab (n' := (SP.staircase m).len) S (phiA b A)
      (fun u => by
        rw [hlm]
        have hu := (S u).1.isLt
        replace hu := lt_of_lt_of_eq hu hlj
        by_cases h : (S u).1.val < b
        · rw [phiA_small b A hAb _ h]; omega
        · exact hAm _ (phiA_mem b A hAb _ (by omega) hu))) ?_ ?_ ?_ ?_
  · -- forward lands in `C_μ(j)`
    intro T hT
    have hT' := hT
    rw [mem_filter] at hT'
    obtain ⟨hS, hbig⟩ := hT'
    rw [mem_soot_staircase] at hS
    rw [mem_filter, mem_soot_staircase]
    refine ⟨⟨isMSTP_relab T _ _ {x | x < b ∨ x ∈ A} (hval T hT) (psiA_strictMonoOn b A hAb) hS.1,
      fun u => ?_⟩, ?_⟩
    · show content u ≤ psiA b A (T u).1.val
      by_cases h : (T u).1.val < b
      · rw [psiA_small b A hAb _ h]; exact hS.2 u
      · have := psiA_ge b A hAb _ (by omega : b ≤ (T u).1.val)
        have := content_lt_part0 μ u
        omega
    · intro k hk1 hk2
      have hi : k - 1 - b < A.card := by omega
      have hmem := A.orderEmbOfFin_mem rfl ⟨k - 1 - b, hi⟩
      obtain ⟨-, u, hu⟩ := mem_bigSet.1
        (show A.orderEmbOfFin rfl ⟨k - 1 - b, hi⟩ ∈ bigSet b T by rw [hbig]; exact hmem)
      refine ⟨u, ?_⟩
      show psiA b A (T u).1.val + 1 = k
      rw [hu]
      have hm' : A.orderEmbOfFin rfl ⟨k - 1 - b, hi⟩ ∈ A := A.orderEmbOfFin_mem rfl _
      unfold psiA
      rw [if_neg (by have := hAb _ hm'; omega), dif_pos hm', symm_orderEmb b A hAb]
      simp only
      omega
  · -- backward lands in the fibre
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨hS1, hsurj⟩ := hS
    rw [mem_soot_staircase] at hS1
    have hSv : ∀ u, (S u).1.val < b + A.card := by
      intro u; have := lt_of_lt_of_eq (S u).1.isLt hlj; omega
    rw [mem_filter, mem_soot_staircase]
    refine ⟨⟨isMSTP_relab S _ _ {y | y < b + A.card} hSv (phiA_strictMonoOn b A hAb) hS1.1,
      fun u => ?_⟩, ?_⟩
    · show content u ≤ phiA b A (S u).1.val
      by_cases h : (S u).1.val < b
      · rw [phiA_small b A hAb _ h]; exact hS1.2 u
      · have := phiA_ge b A hAb _ (by omega : b ≤ (S u).1.val)
        have := content_lt_part0 μ u
        omega
    · ext x
      rw [mem_bigSet]
      constructor
      · rintro ⟨hbx, u, hu⟩
        change phiA b A (S u).1.val = x at hu
        by_cases h : (S u).1.val < b
        · rw [phiA_small b A hAb _ h] at hu; omega
        · rw [← hu]; exact phiA_mem b A hAb _ (by omega) (hSv u)
      · intro hx
        refine ⟨hAb x hx, ?_⟩
        set i := (A.orderIsoOfFin rfl).symm ⟨x, hx⟩
        obtain ⟨u, hu⟩ := hsurj (b + i.val + 1) (by omega) (by have := i.isLt; omega)
        refine ⟨u, ?_⟩
        change phiA b A (S u).1.val = x
        have : (S u).1.val = b + i.val := by simp only [Filling.absv] at hu; omega
        rw [this]
        unfold phiA
        rw [if_neg (by omega), dif_pos (by simp)]
        have : (⟨b + i.val - b, by simp⟩ : Fin A.card) = i := by ext; simp
        rw [this, orderEmb_symm b A hAb]
  · intro T hT
    funext u
    show (⟨phiA b A (psiA b A (T u).1.val), _⟩, (T u).2) = T u
    ext
    · exact phiA_psiA b A hAb _ (hval T hT u)
    · rfl
  · intro S hS
    funext u
    show (⟨psiA b A (phiA b A (S u).1.val), _⟩, (S u).2) = S u
    ext
    · have := lt_of_lt_of_eq (S u).1.isLt hlj
      exact psiA_phiA b A hAb _ (by omega)
    · rfl

theorem part0_pos (μ : SP) (hμ : 0 < μ.len) : 0 < μ.part 0 := by
  have : 0 < μ.parts.length := hμ
  simp only [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
    Option.getD_some]
  exact μ.pos _ (List.getElem_mem this)

theorem sum_get_eq_size (μ : SP) : ∑ i : Fin μ.parts.length, μ.parts.get i = μ.size := by
  simp [SP.size, List.sum_ofFn]

/-- Every tableau in `SOOT(δ_m/μ)` uses between `1` and `|μ|` large letters. -/
theorem bigSet_bounds (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (T)
    (hT : T ∈ SP.SOOTL (SP.staircase m) μ.parts) :
    1 ≤ (bigSet (μ.part 0 - 1) T).card ∧ (bigSet (μ.part 0 - 1) T).card ≤ μ.size := by
  refine ⟨?_, (bigSet_card_le _ T).trans (sum_get_eq_size μ).le⟩
  have ha := part0_pos μ hμ
  have hl : 0 < μ.parts.length := hμ
  have ht : μ.part 0 - 1 < μ.parts.get ⟨0, hl⟩ := by
    rw [← getD_eq_get']; simp only [SP.part] at ha ⊢; omega
  let u : Cell μ.parts.length (fun i => μ.parts.get i) := ⟨⟨0, hl⟩, ⟨μ.part 0 - 1, ht⟩⟩
  have hc := ((mem_soot_staircase m _ T).1 hT).2 u
  apply card_pos.2
  refine ⟨(T u).1.val, mem_bigSet.2 ⟨?_, u, rfl⟩⟩
  simpa [content, u] using hc

theorem cmu_eq_zero (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) (j : ℕ)
    (hj : j ≤ (Ico (μ.part 0 - 1) m).card) (hj' : j = 0 ∨ μ.size < j) : cmu μ j = 0 := by
  classical
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hj
  rw [← hAc, ← stair_fiber_card μ hμ m hm A hA, card_eq_zero, filter_eq_empty_iff]
  intro T hT hTA
  have := bigSet_bounds μ hμ m T hT
  rw [hTA, hAc] at this
  omega

/-- **Theorem (thm:stpoly), binomial positivity.** For `m ≥ μ_1`,
  `|SOOT(δ_m/μ)| = ∑_{j=1}^{|μ|} c_μ(j) C(m-μ_1+1, j)`, and `c_μ(|μ|) = 2^{|μ|-ℓ} g^μ`. -/
theorem thm_stpoly_binom (μ : SP) (hμ : 0 < μ.len) (m : ℕ) (hm : μ.part 0 ≤ m) :
    SP.sootCard (SP.staircase m) μ =
      ∑ j ∈ Finset.Icc 1 μ.size, cmu μ j * (m - μ.part 0 + 1).choose j := by
  classical
  have ha := part0_pos μ hμ
  set b := μ.part 0 - 1
  set L := m - μ.part 0 + 1
  have hL : (Ico b m).card = L := by simp [b, L]; omega
  unfold SP.sootCard
  rw [card_eq_sum_card_fiberwise (f := bigSet b) (t := (Ico b m).powerset)]
  · rw [Finset.sum_congr rfl (fun A hA => stair_fiber_card μ hμ m hm A (mem_powerset.1 hA)),
      Finset.sum_powerset_apply_card (fun j => cmu μ j), hL]
    simp only [smul_eq_mul]
    have h1 : ∑ j ∈ range (L + 1), L.choose j * cmu μ j =
        ∑ j ∈ range (L + 1) ∩ Icc 1 μ.size, L.choose j * cmu μ j := by
      symm
      apply Finset.sum_subset inter_subset_left
      intro j hj hj'
      rw [mem_inter, not_and] at hj'
      have := hj' hj
      rw [mem_Icc] at this
      rw [cmu_eq_zero μ hμ m hm j (by rw [hL]; simp at hj; omega) (by omega), mul_zero]
    have h2 : ∑ j ∈ Icc 1 μ.size, cmu μ j * L.choose j =
        ∑ j ∈ range (L + 1) ∩ Icc 1 μ.size, cmu μ j * L.choose j := by
      symm
      apply Finset.sum_subset inter_subset_right
      intro j hj hj'
      rw [mem_inter, not_and'] at hj'
      have := hj' hj
      rw [mem_range] at this
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [h1, h2]
    apply Finset.sum_congr rfl
    intro j _; ring
  · intro T hT
    rw [Finset.mem_coe, mem_powerset]
    intro x hx
    rw [mem_bigSet] at hx
    obtain ⟨h1, u, rfl⟩ := hx
    have := lt_of_lt_of_eq (T u).1.isLt (staircase_len m)
    exact mem_Ico.2 ⟨h1, this⟩

/-! ### `cmu_top`: top coefficient -/

section CmuTop

variable (μ : SP)

/-- Shorthand: cells of `μ` in the `Cell` encoding. -/
abbrev MCell := Cell μ.parts.length (fun i => μ.parts.get i)

theorem mem_skewCells_empty (i t : ℕ) :
    (i, t) ∈ SP.skewCells μ SP.empty ↔ i < μ.parts.length ∧ t < μ.parts.getD i 0 := by
  simp only [SP.skewCells, SP.cells, mem_filter, mem_product, mem_range]
  have e0 : SP.empty.part i = 0 := by simp [SP.empty, SP.part]
  rw [e0]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hgap := strict_gap μ.parts μ.strict (k := 0) (i := i) (by omega) h1
    refine ⟨⟨⟨h1, ?_⟩, h2⟩, Nat.zero_le _⟩
    simp only [SP.part]
    omega

/-- Cells of `μ` as a `Cell` and as a member of `skewCells μ ∅`. -/
def cellEquiv : MCell μ ≃ SP.skewCells μ SP.empty where
  toFun u := ⟨(u.1.val, u.2.val), (mem_skewCells_empty μ _ _).2
    ⟨u.1.isLt, by rw [getD_eq_get' _ _ u.1.isLt]; exact u.2.isLt⟩⟩
  invFun v :=
    have h := (mem_skewCells_empty μ v.1.1 v.1.2).1 v.2
    ⟨⟨v.1.1, h.1⟩, ⟨v.1.2, by
      show v.1.2 < μ.parts.get ⟨v.1.1, h.1⟩
      rw [← getD_eq_get']; exact h.2⟩⟩
  left_inv u := by rfl
  right_inv v := by rfl

theorem card_MCell : Fintype.card (MCell μ) = μ.size := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_get_eq_size μ

theorem card_skewCells_empty : (SP.skewCells μ SP.empty).card = μ.size := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (cellEquiv μ), card_MCell]

theorem card_offdiag : Fintype.card {u : MCell μ // 0 < content u} = μ.size - μ.len := by
  classical
  have h1 : Fintype.card {u : MCell μ // 0 < content u} =
      Fintype.card {u : MCell μ // ¬ content u = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun u => Nat.pos_iff_ne_zero))
  have h2 : Fintype.card {u : MCell μ // content u = 0} = μ.len := by
    rw [show μ.len = Fintype.card (Fin μ.parts.length) by simp [SP.len]]
    apply Fintype.card_congr
    exact {
      toFun := fun u => u.1.1
      invFun := fun i => ⟨⟨i, ⟨0, μ.pos _ (List.getElem_mem i.isLt)⟩⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨i, ⟨t, ht⟩⟩, h⟩
        simp only [content] at h
        subst h
        rfl
      right_inv := fun i => rfl }
  rw [h1, Fintype.card_subtype_compl, card_MCell, h2]

end CmuTop

theorem cmu_top (μ : SP) (hμ : 0 < μ.len) :
    cmu μ μ.size = 2 ^ (μ.size - μ.len) * SP.g μ SP.empty := by
  classical
  rw [← card_offdiag μ]
  obtain ⟨s, hs⟩ : ∃ s, s = μ.size := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨b, hb⟩ : ∃ b, b = μ.part 0 - 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    have hl : 0 < μ.parts.length := hμ
    rw [hs, ← card_MCell]
    exact Fintype.card_pos_iff.2 ⟨⟨⟨0, hl⟩, ⟨0, μ.pos _ (List.getElem_mem hl)⟩⟩⟩
  have ha := part0_pos μ hμ
  have hn := staircase_len (μ.part 0 - 1 + s)
  have hN := card_skewCells_empty μ
  let e := cellEquiv μ
  -- facts about members of `C_μ(|μ|)`
  have key : ∀ T ∈ (SP.SOOTL (SP.staircase (μ.part 0 - 1 + s)) μ.parts).filter
      (fun T => ∀ k, μ.part 0 ≤ k → k ≤ μ.part 0 - 1 + s → ∃ u, T.absv u = k),
      IsMSTP T ∧ (∀ u, b ≤ (T u).1.val) ∧ (∀ u v, (T u).1.val = (T v).1.val → u = v) := by
    intro T hT
    rw [mem_filter, mem_soot_staircase] at hT
    obtain ⟨⟨hM, -⟩, hsurj⟩ := hT
    set V := (univ : Finset (MCell μ)).image fun u => (T u).1.val
    have hsub : Ico b (b + s) ⊆ V := by
      intro x hx
      rw [mem_Ico] at hx
      obtain ⟨u, hu⟩ := hsurj (x + 1) (by omega) (by omega)
      exact mem_image.2 ⟨u, mem_univ _, by simp only [Filling.absv] at hu; omega⟩
    have hVc : V.card ≤ s := by
      calc V.card ≤ (univ : Finset (MCell μ)).card := card_image_le
        _ = s := by rw [card_univ, card_MCell, hs]
    have hV : Ico b (b + s) = V := eq_of_subset_of_card_le hsub (by simp; omega)
    refine ⟨hM, fun u => ?_, fun u v huv => ?_⟩
    · have : (T u).1.val ∈ V := mem_image.2 ⟨u, mem_univ _, rfl⟩
      rw [← hV, mem_Ico] at this
      exact this.1
    · have hc : V.card = (univ : Finset (MCell μ)).card := by
        rw [← hV, card_univ, card_MCell, Nat.card_Ico]; omega
      exact (card_image_iff.1 hc) (mem_univ u) (mem_univ v) huv
  -- row / column relations between cells
  have row_cd : ∀ (T : Filling (SP.staircase (μ.part 0 - 1 + s)).len μ.parts.length
      (fun i => μ.parts.get i)), IsMSTP T → ∀ c c' : MCell μ, c'.1 = c.1 →
      c'.2.val = c.2.val + 1 → T.cd c ≤ T.cd c' := by
    intro T hM c c' h1 h2
    obtain ⟨i, t⟩ := c
    obtain ⟨i', t'⟩ := c'
    simp only at h1 h2
    obtain rfl : i' = i := h1
    have ht : t.val + 1 < μ.parts.get i' := by have := t'.isLt; omega
    have h := hM.row_mono i' t.val ht
    have : t' = ⟨t.val + 1, ht⟩ := Fin.ext h2
    subst this
    exact h
  have col_cd : ∀ (T : Filling (SP.staircase (μ.part 0 - 1 + s)).len μ.parts.length
      (fun i => μ.parts.get i)), IsMSTP T → ∀ c c' : MCell μ, c'.1.val = c.1.val + 1 →
      c'.2.val + 1 = c.2.val → T.cd c ≤ T.cd c' := by
    intro T hM c c' h1 h2
    exact hM.col_mono c.1 c'.1 c.2.val c'.2.val c.2.isLt c'.2.isLt h1.symm (by omega)
  have bnd1 : ∀ x : Fin (SP.staircase (μ.part 0 - 1 + s)).len,
      x.val - b < (SP.skewCells μ SP.empty).card := by
    intro x
    have h1 : x.val < μ.part 0 - 1 + s := lt_of_lt_of_eq x.isLt hn
    have h2 : x.val - b < s := by omega
    exact lt_of_lt_of_eq h2 (by rw [hN, hs])
  have bnd2 : ∀ y : Fin (SP.skewCells μ SP.empty).card,
      b + y.val < (SP.staircase (μ.part 0 - 1 + s)).len := by
    intro y
    have h1 : y.val < μ.size := lt_of_lt_of_eq y.isLt hN
    have h2 : b + y.val < μ.part 0 - 1 + s := by omega
    exact lt_of_lt_of_eq h2 hn.symm
  unfold cmu
  have ht : ((SP.SYT μ SP.empty) ×ˢ (univ : Finset ({u : MCell μ // 0 < content u} → Bool))).card =
      2 ^ Fintype.card {u : MCell μ // 0 < content u} * SP.g μ SP.empty := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, SP.g, mul_comm]
  rw [← ht]
  refine Finset.card_bij'
    (fun T _ => ((fun v => ⟨(T (e.symm v)).1.val - b, bnd1 _⟩),
      fun w => (T w.1).2))
    (fun Yp _ => fun u =>
      (⟨b + (Yp.1 (e u)).val, bnd2 _⟩,
       if h : 0 < content u then Yp.2 ⟨u, h⟩ else false))
    ?_ ?_ ?_ ?_
  · -- forward lands in `SYT × marks`
    intro T hT
    obtain ⟨hM, hge, hinj⟩ := key T hT
    rw [mem_product]
    refine ⟨?_, mem_univ _⟩
    simp only [SP.SYT, mem_filter, mem_univ, true_and]
    have hlt : ∀ c c' : MCell μ, T.cd c ≤ T.cd c' → c ≠ c' → (T c).1.val < (T c').1.val := by
      intro c c' h hne
      have h1 := absv_le_of_cd_le T c c' h
      simp only [Filling.absv] at h1
      rcases Nat.lt_or_ge (T c).1.val (T c').1.val with h2 | h2
      · exact h2
      · exact absurd (hinj c c' (by omega)) hne
    refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩, ?_, ?_⟩
    · intro v w hvw
      simp only [Fin.mk.injEq] at hvw
      have := hinj (e.symm v) (e.symm w)
        (by have := hge (e.symm v); have := hge (e.symm w); omega)
      exact e.symm.injective this
    · intro u v h1 h2
      show (T (e.symm u)).1.val - b < (T (e.symm v)).1.val - b
      have := hlt (e.symm u) (e.symm v)
        (row_cd T hM _ _ (Fin.ext h1) h2)
        (fun h => by have := congrArg (fun c : MCell μ => c.2.val) h; simp [e, cellEquiv] at this; omega)
      have := hge (e.symm u)
      omega
    · intro u v h1 h2
      show (T (e.symm u)).1.val - b < (T (e.symm v)).1.val - b
      have := hlt (e.symm u) (e.symm v)
        (col_cd T hM _ _ h1 h2)
        (fun h => by have := congrArg (fun c : MCell μ => c.1.val) h; simp [e, cellEquiv] at this; omega)
      have := hge (e.symm u)
      omega
  · -- backward lands in `C_μ(|μ|)`
    rintro ⟨Y, p⟩ hYp
    rw [mem_product] at hYp
    have hY : SP.IsSYT μ SP.empty Y := by
      have := hYp.1; simp only [SP.SYT, mem_filter, mem_univ, true_and] at this; exact this
    set T : Filling (SP.staircase (μ.part 0 - 1 + s)).len μ.parts.length
        (fun i => μ.parts.get i) := fun u =>
      (⟨b + (Y (e u)).val, bnd2 _⟩,
       if h : 0 < content u then p ⟨u, h⟩ else false) with hTdef
    have hval : ∀ u, (T u).1.val = b + (Y (e u)).val := fun u => rfl
    have hcd : ∀ c c' : MCell μ, Y (e c) < Y (e c') → T.cd c ≤ T.cd c' := by
      intro c c' h
      simp only [Filling.cd, Filling.absv]
      rw [code_succ_le_iff, hval, hval]
      left
      have : (Y (e c)).val < (Y (e c')).val := h
      omega
    have hne : ∀ c c' : MCell μ, T.absv c = T.absv c' → c = c' := by
      intro c c' h
      simp only [Filling.absv, hval] at h
      have : Y (e c) = Y (e c') := Fin.ext (by omega)
      exact e.injective (hY.1.1 this)
    have hM : IsMSTP T := by
      constructor
      · intro i t h
        exact hcd _ _ (hY.2.1 _ _ rfl rfl)
      · intro i i' t t' ht ht' h1 h2
        exact hcd _ _ (hY.2.2 _ _ (show i'.val = i.val + 1 by omega) (show t' + 1 = t by omega))
      · intro i t t' ht ht' htt _ _ h
        have := congrArg (fun c : MCell μ => c.2.val) (hne _ _ h)
        simp at this; omega
      · intro i i' t t' ht ht' hii _ _ _ h
        have := congrArg (fun c : MCell μ => c.1) (hne _ _ h)
        simp at this; exact absurd this (ne_of_lt hii)
      · intro i h
        simp [T, Filling.pr, content]
    rw [mem_filter, mem_soot_staircase]
    refine ⟨⟨hM, fun u => ?_⟩, fun k hk1 hk2 => ?_⟩
    · rw [hval]
      have := content_lt_part0 μ u
      omega
    · have hk : k - 1 - b < (SP.skewCells μ SP.empty).card := by rw [hN]; omega
      obtain ⟨v, hv⟩ := hY.1.2 ⟨k - 1 - b, hk⟩
      refine ⟨e.symm v, ?_⟩
      simp only [Filling.absv, hval, Equiv.apply_symm_apply, hv]
      omega
  · -- left inverse
    intro T hT
    obtain ⟨hM, hge, -⟩ := key T hT
    funext u
    ext
    · simp only [Equiv.symm_apply_apply]
      have := hge u
      omega
    · show (if h : 0 < content u then (T u).2 else false) = (T u).2
      split
      · rfl
      · rename_i h
        obtain ⟨i, ⟨t, ht⟩⟩ := u
        simp only [content] at h
        have h0 : t = 0 := by omega
        subst h0
        exact (hM.diag i ht).symm
  · -- right inverse
    rintro ⟨Y, p⟩ _
    ext
    · simp
    · rename_i w
      simp [w.2]

/-! ### `g^μ > 0`: the row-reading tableau -/

theorem g_pos (la μ : SP) : 0 < SP.g la μ := by
  classical
  set S := SP.skewCells la μ
  let rk : ℕ × ℕ → ℕ := fun u => (S.filter fun v => toLex v < toLex u).card
  have rk_lt : ∀ u ∈ S, rk u < S.card := fun u hu =>
    card_lt_card (filter_ssubset.2 ⟨u, hu, lt_irrefl _⟩)
  have rk_mono : ∀ u ∈ S, ∀ v, toLex u < toLex v → rk u < rk v := by
    intro u hu v huv
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, mem_filter.2 ⟨hu, huv⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
    · intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans huv⟩
  let T : S → Fin S.card := fun u => ⟨rk u.1, rk_lt u.1 u.2⟩
  have hinj : Function.Injective T := by
    intro u v h
    simp only [T, Fin.mk.injEq] at h
    rcases lt_trichotomy (toLex u.1) (toLex v.1) with h' | h' | h'
    · exact absurd h (rk_mono _ u.2 _ h').ne
    · exact Subtype.ext (toLex.injective h')
    · exact absurd h (rk_mono _ v.2 _ h').ne'
  have hT : SP.IsSYT la μ T := by
    refine ⟨(Fintype.bijective_iff_injective_and_card T).2 ⟨hinj, by simp⟩, ?_, ?_⟩
    · intro u v h1 h2
      show rk u.1 < rk v.1
      apply rk_mono _ u.2
      rw [Prod.Lex.toLex_lt_toLex]
      right; exact ⟨h1.symm, by omega⟩
    · intro u v h1 h2
      show rk u.1 < rk v.1
      apply rk_mono _ u.2
      rw [Prod.Lex.toLex_lt_toLex]
      left; omega
  apply card_pos.2 ⟨T, ?_⟩
  simp [SP.SYT, hT]

/-! ### The connector -/

/-- `binom(X - b, j)` as a polynomial, `b = μ_1 - 1`. -/
noncomputable def binomPoly (b : ℚ) (j : ℕ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * (descPochhammer ℚ j).comp (X - C b)

theorem binomPoly_monicPart (b : ℚ) (j : ℕ) :
    ((descPochhammer ℚ j).comp (X - C b)).Monic ∧
      ((descPochhammer ℚ j).comp (X - C b)).natDegree = j := by
  have h1 : (X - C b).Monic := monic_X_sub_C b
  have h2 : (X - C b).natDegree = 1 := natDegree_X_sub_C b
  refine ⟨(monic_descPochhammer ℚ j).comp h1 (by rw [h2]; norm_num), ?_⟩
  rw [natDegree_comp, h2, descPochhammer_natDegree, mul_one]

theorem binomPoly_natDegree_le (b : ℚ) (j : ℕ) : (binomPoly b j).natDegree ≤ j := by
  unfold binomPoly
  exact (natDegree_C_mul_le _ _).trans (binomPoly_monicPart b j).2.le

theorem binomPoly_coeff (b : ℚ) (j : ℕ) : (binomPoly b j).coeff j = (j.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [coeff_C_mul]
  obtain ⟨hm, hd⟩ := binomPoly_monicPart b j
  have : ((descPochhammer ℚ j).comp (X - C b)).coeff j = 1 := by
    have := hm.leadingCoeff; rwa [leadingCoeff, hd] at this
  rw [this, mul_one]

theorem binomPoly_eval (b : ℚ) (j N : ℕ) :
    (binomPoly b j).eval ((N : ℚ) + b) = (N.choose j : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_comp]
  simp only [eval_sub, eval_X, eval_C, add_sub_cancel_right]
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem binomPoly_eval_b (b : ℚ) (j : ℕ) (hj : 1 ≤ j) : (binomPoly b j).eval b = 0 := by
  have := binomPoly_eval b j 0
  simp only [Nat.cast_zero, zero_add] at this
  rw [this, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- **Theorem (thm:stpoly), polynomial form.** Degree `|μ|`, leading coefficient
  `2^{|μ|-ℓ(μ)} g^μ / |μ|!`, and vanishing at `m = μ_1 - 1`. Follows from `thm_stpoly_binom`
  and `cmu_top`. -/
theorem thm_stpoly (μ : SP) (hμ : 0 < μ.len) :
    ∃ P : ℚ[X], P.natDegree = μ.size ∧
      P.leadingCoeff = 2 ^ (μ.size - μ.len) * (SP.g μ SP.empty : ℚ) / μ.size.factorial ∧
      P.eval ((μ.part 0 : ℚ) - 1) = 0 ∧
      ∀ m, μ.part 0 ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ := by
  set b : ℚ := (μ.part 0 : ℚ) - 1
  set s := μ.size
  let P : ℚ[X] := ∑ j ∈ Icc 1 s, C (cmu μ j : ℚ) * binomPoly b j
  have hdeg : P.natDegree ≤ s := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((binomPoly_natDegree_le b j).trans (mem_Icc.1 hj).2)
  have hs1 : 1 ≤ s := by
    have hp : 0 < μ.part 0 := by
      have : 0 < μ.parts.length := hμ
      simp only [SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
        Option.getD_some]
      exact μ.pos _ (List.getElem_mem this)
    have : μ.part 0 ≤ s := by
      have : 0 < μ.parts.length := hμ
      simp only [s, SP.size, SP.part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this,
        Option.getD_some]
      exact List.le_sum_of_mem (List.getElem_mem this)
    omega
  have hcoeff : P.coeff s = (cmu μ s : ℚ) * (s.factorial : ℚ)⁻¹ := by
    simp only [P, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_eq_single s]
    · rw [binomPoly_coeff]
    · intro j hj hjs
      have : j < s := lt_of_le_of_ne (mem_Icc.1 hj).2 hjs
      rw [coeff_eq_zero_of_natDegree_lt ((binomPoly_natDegree_le b j).trans_lt this), mul_zero]
    · intro h; exact absurd (mem_Icc.2 ⟨hs1, le_rfl⟩) h
  have hc : (cmu μ s : ℚ) = 2 ^ (s - μ.len) * (SP.g μ SP.empty : ℚ) := by
    rw [cmu_top μ hμ]; push_cast; ring
  have hne : P.coeff s ≠ 0 := by
    rw [hcoeff, hc]
    have := g_pos μ SP.empty
    positivity
  have hnd : P.natDegree = s := le_antisymm hdeg (le_natDegree_of_ne_zero hne)
  refine ⟨P, hnd, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hnd, hcoeff, hc, div_eq_mul_inv]
  · simp only [P, eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_eq_zero
    intro j hj
    rw [binomPoly_eval_b b j (mem_Icc.1 hj).1, mul_zero]
  · intro m hm
    rw [thm_stpoly_binom μ hμ m hm]
    simp only [P, eval_finsetSum, eval_mul, eval_C]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have : (m : ℚ) = ((m - μ.part 0 + 1 : ℕ) : ℚ) + b := by
      simp only [b]; push_cast [Nat.cast_sub hm]; ring
    rw [this, binomPoly_eval]

/-- Vanishing one step below the range, for every polynomial that agrees with the counts
  (from `thm_stpoly` and uniqueness of interpolation). -/
theorem prop_vanish (μ : SP) (hμ : 0 < μ.len) (P : ℚ[X])
    (hP : ∀ m, μ.part 0 ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ) :
    P.eval ((μ.part 0 : ℚ) - 1) = 0 := by
  obtain ⟨Q, -, -, hQ0, hQ⟩ := thm_stpoly μ hμ
  have hinf : ((fun m : ℕ => (m : ℚ)) '' Set.Ici (μ.part 0)).Infinite :=
    (Set.Ici_infinite _).image Nat.cast_injective.injOn
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hinf.mono ?_
    rintro _ ⟨m, hm, rfl⟩
    show P.eval (m : ℚ) = Q.eval (m : ℚ)
    rw [hP m hm, hQ m hm]
  rw [hPQ, hQ0]

/-! ## Explicit staircase polynomials (proved in the note by interpolation + Theorem 19) -/

/-! ### Explicit staircase polynomials: exact values and interpolation -/

/-- `2 R_a(δ_m^{(s)})` by the reflection formula (computable). -/
def R2_fu (m a s : ℕ) : ℤ :=
  (∑ d ∈ range (m + a + 2), (Mult ((m : ℤ) - (m - s : ℕ) - d) ((a : ℤ) - 0 - d) d -
      Mult ((m : ℤ) - 0 + 1 - d) ((a : ℤ) - (m - s : ℕ) - 1 - d) d)) -
  if s < m then ∑ d ∈ range (m + a + 2), (Mult ((m : ℤ) - (m - s : ℕ) - d) ((a : ℤ) - 1 - d) d -
      Mult ((m : ℤ) - 1 + 1 - d) ((a : ℤ) - (m - s : ℕ) - 1 - d) d) else 0

def W_fu (m a s : ℕ) : ℤ := if s = 0 then 0 else R2_fu m a s

def TV_fu (m a b : ℕ) : ℤ :=
  ∑ s ∈ range m, (W_fu m a (s + 1) * W_fu m b s - W_fu m a s * W_fu m b (s + 1))

theorem R2_fu_eq (m a s : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m) :
    2 * (SP.R (SP.truncStaircase m s) a : ℤ) = R2_fu m a s := by
  rw [prop_schroder_b m a s ha ham hs hsm, prop_schroder_c (m - s) 0 m a (by omega) (by omega)
    (by omega) ham, R2_fu]
  congr 1
  rcases Nat.lt_or_ge s m with h | h
  · rw [if_pos h, prop_schroder_c (m - s) 1 m a (by omega) (by omega) (by omega) ham]; simp
  · rw [if_neg (by omega), show m - s = 0 by omega, schr, dif_pos (by omega)]; simp

theorem R_trunc_zero_fu (la : SP) (a : ℕ) : SP.R (la.trunc 0) a = if a = 0 then 1 else 0 := by
  classical
  unfold SP.R
  split_ifs with h
  · rfl
  · apply Finset.card_eq_zero.2
    apply Finset.eq_empty_of_forall_notMem
    intro T _
    have hl : 0 < [a].length := by simp
    have h0 : 0 < [a].get ⟨0, hl⟩ := by simp; omega
    have := (T ⟨⟨0, hl⟩, ⟨0, h0⟩⟩).1.isLt
    simp [SP.trunc, SP.len] at this

theorem W_fu_eq (m a s : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hsm : s ≤ m) :
    W_fu m a s = 2 * (SP.R ((SP.staircase m).trunc s) a : ℤ) := by
  unfold W_fu
  split_ifs with h
  · subst h; rw [R_trunc_zero_fu, if_neg (by omega)]; simp
  · rw [← R2_fu_eq m a s ha ham (by omega) hsm]; rfl

theorem T_val_fu (m a b : ℕ) (hab : b < a) (hb : 1 ≤ b) (ham : a ≤ m) :
    4 * (SP.T (SP.staircase m) a b : ℤ) = TV_fu m a b := by
  rw [cor_tworow _ a b hab hb, staircase_len, OneRow.sum_Icc_one, mul_sum, TV_fu]
  apply sum_congr rfl
  intro s hs
  have hs' : s < m := by simpa using hs
  rw [W_fu_eq m a (s + 1) (by omega) ham (by omega), W_fu_eq m b s hb (by omega) (by omega),
    W_fu_eq m a s (by omega) ham (by omega), W_fu_eq m b (s + 1) hb (by omega) (by omega),
    Nat.add_sub_cancel]
  ring

theorem interp_fu (μ : SP) (hμ : 0 < μ.len) (a D : ℕ) (ha : μ.part 0 = a) (hD : μ.size = D)
    (P : Polynomial ℚ) (hP : P.natDegree ≤ D)
    (hv : ∀ i ≤ D, P.eval ((a + i : ℕ) : ℚ) = SP.sootCard (SP.staircase (a + i)) μ) :
    ∀ m, a ≤ m → P.eval (m : ℚ) = SP.sootCard (SP.staircase m) μ := by
  obtain ⟨Q, hQd, -, -, hQ⟩ := thm_stpoly μ hμ
  rw [ha, hD] at *
  have hPQ : P = Q := by
    apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      ((range (D + 1)).image fun i => ((a + i : ℕ) : ℚ))
    · rw [card_image_of_injective _ (fun i j h => by simpa using h), card_range]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le P Q) ?_
      refine max_lt ?_ ?_
      · exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hP) (by exact_mod_cast Nat.lt_succ_self D)
      · exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hQd.le)
          (by exact_mod_cast Nat.lt_succ_self D)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      rw [hv i (by simpa [Nat.lt_succ_iff] using hi), hQ _ (by omega)]
  intro m hm
  rw [hPQ, hQ m hm]

def sp2_fu (a b : ℕ) (h : b < a) (hb : 0 < b) : SP :=
  ⟨[a, b], by simpa using h, by intro p hp; simp at hp; omega⟩

theorem soot_sp2_fu (m a b : ℕ) (h : b < a) (hb : 0 < b) (ham : a ≤ m) :
    (SP.sootCard (SP.staircase m) (sp2_fu a b h hb) : ℚ) = (TV_fu m a b : ℚ) / 4 := by
  have := T_val_fu m a b h hb ham
  have e : SP.sootCard (SP.staircase m) (sp2_fu a b h hb) = SP.T (SP.staircase m) a b := by
    simp [SP.sootCard, SP.T, sp2_fu, show b ≠ 0 by omega]
  rw [e, ← this]; push_cast; ring

theorem T21_staircase (m : ℕ) (hm : 2 ≤ m) :
    (SP.T (SP.staircase m) 2 1 : ℚ) = (m - 1) * (m ^ 2 + m - 3) / 3 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 3 : ℚ) * ((Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X - 3))
  have hP : P.natDegree ≤ 3 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 2 1 (by norm_num) (by norm_num)) (by decide) 2 3 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 2 1 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (2 + 0) 2 1 = 4 by decide]; simp [P]; norm_num
      · rw [show TV_fu (2 + 1) 2 1 = 24 by decide]; simp [P]; norm_num
      · rw [show TV_fu (2 + 2) 2 1 = 68 by decide]; simp [P]; norm_num
      · rw [show TV_fu (2 + 3) 2 1 = 144 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 2 1 =
      SP.sootCard (SP.staircase m) (sp2_fu 2 1 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T31_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.T (SP.staircase m) 3 1 : ℚ) = (m ^ 2 - 3) * (m ^ 2 - 4) / 3 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 3 : ℚ) * ((Polynomial.X ^ 2 - 3) * (Polynomial.X ^ 2 - 4))
  have hP : P.natDegree ≤ 4 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 3 1 (by norm_num) (by norm_num)) (by decide) 3 4 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 3 1 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (3 + 0) 3 1 = 40 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 1) 3 1 = 208 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 2) 3 1 = 616 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 3) 3 1 = 1408 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 4) 3 1 = 2760 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 3 1 =
      SP.sootCard (SP.staircase m) (sp2_fu 3 1 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T32_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.T (SP.staircase m) 3 2 : ℚ) =
      (m - 2) * (2 * m ^ 4 + 4 * m ^ 3 - 17 * m ^ 2 - 34 * m + 60) / 15 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 15 : ℚ) * ((Polynomial.X - 2) * (2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 - 17 * Polynomial.X ^ 2 - 34 * Polynomial.X + 60))
  have hP : P.natDegree ≤ 5 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 3 2 (by norm_num) (by norm_num)) (by decide) 3 5 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 3 2 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (3 + 0) 3 2 = 20 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 1) 3 2 = 224 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 2) 3 2 = 972 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 3) 3 2 = 2880 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 4) 3 2 = 6884 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 5) 3 2 = 14304 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 3 2 =
      SP.sootCard (SP.staircase m) (sp2_fu 3 2 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T41_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 1 : ℚ) = (m - 3) * (m ^ 4 + 3 * m ^ 3 - m ^ 2 - 13 * m - 15) / 5 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 5 : ℚ) * ((Polynomial.X - 3) * (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 - Polynomial.X ^ 2 - 13 * Polynomial.X - 15))
  have hP : P.natDegree ≤ 5 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 4 1 (by norm_num) (by norm_num)) (by decide) 4 5 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 4 1 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (4 + 0) 4 1 = 292 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 1) 4 1 = 1432 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 2) 4 1 = 4356 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 3) 4 1 = 10480 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 4) 4 1 = 21796 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 5) 4 1 = 40968 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 4 1 =
      SP.sootCard (SP.staircase m) (sp2_fu 4 1 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T42_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 2 : ℚ) =
      (m - 3) * (m ^ 5 + 3 * m ^ 4 - 8 * m ^ 3 - 36 * m ^ 2 + 16 * m + 60) / 9 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 9 : ℚ) * ((Polynomial.X - 3) * (Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 - 36 * Polynomial.X ^ 2 + 16 * Polynomial.X + 60))
  have hP : P.natDegree ≤ 6 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 4 2 (by norm_num) (by norm_num)) (by decide) 4 6 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 4 2 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (4 + 0) 4 2 = 368 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 1) 4 2 = 2880 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 2) 4 2 = 11728 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 3) 4 2 = 34976 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 4) 4 2 = 86320 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 5) 4 2 = 187168 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 6) 4 2 = 369040 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 4 2 =
      SP.sootCard (SP.staircase m) (sp2_fu 4 2 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T43_staircase (m : ℕ) (hm : 4 ≤ m) :
    (SP.T (SP.staircase m) 4 3 : ℚ) =
      (m - 3) * (2 * m ^ 6 + 6 * m ^ 5 - 31 * m ^ 4 - 135 * m ^ 3 + 197 * m ^ 2 + 633 * m - 861) /
        63 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 63 : ℚ) * ((Polynomial.X - 3) * (2 * Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 - 31 * Polynomial.X ^ 4 - 135 * Polynomial.X ^ 3 + 197 * Polynomial.X ^ 2 + 633 * Polynomial.X - 861))
  have hP : P.natDegree ≤ 7 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 4 3 (by norm_num) (by norm_num)) (by decide) 4 7 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 4 3 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (4 + 0) 4 3 = 164 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 1) 4 3 = 2664 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 2) 4 3 = 15364 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 3) 4 3 = 58064 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 4) 4 3 = 171940 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 5) 4 3 = 432824 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 6) 4 3 = 968964 by decide]; simp [P]; norm_num
      · rw [show TV_fu (4 + 7) 4 3 = 1983904 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 4 3 =
      SP.sootCard (SP.staircase m) (sp2_fu 4 3 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring
theorem T51_staircase (m : ℕ) (hm : 5 ≤ m) :
    (SP.T (SP.staircase m) 5 1 : ℚ) =
      2 * (m + 2) * (m - 4) * (2 * m ^ 4 + 4 * m ^ 3 - m ^ 2 - 30 * m - 45) / 45 := by
  set P : Polynomial ℚ := Polynomial.C (2 / 45 : ℚ) * ((Polynomial.X + 2) * (Polynomial.X - 4) * (2 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 - Polynomial.X ^ 2 - 30 * Polynomial.X - 45))
  have hP : P.natDegree ≤ 6 := by simp only [P]; compute_degree
  have key := interp_fu (sp2_fu 5 1 (by norm_num) (by norm_num)) (by decide) 5 6 rfl rfl P hP
    (fun i hi => by
      rw [soot_sp2_fu _ 5 1 _ _ (by omega)]
      interval_cases i
      · rw [show TV_fu (5 + 0) 5 1 = 1904 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 1) 5 1 = 9088 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 2) 5 1 = 28176 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 3) 5 1 = 70336 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 4) 5 1 = 152944 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 5) 5 1 = 301504 by decide]; simp [P]; norm_num
      · rw [show TV_fu (5 + 6) 5 1 = 551824 by decide]; simp [P]; norm_num) m hm
  have e : SP.T (SP.staircase m) 5 1 =
      SP.sootCard (SP.staircase m) (sp2_fu 5 1 (by norm_num) (by norm_num)) := by
    simp [SP.sootCard, SP.T, sp2_fu]
  rw [e, ← key]; simp [P]; ring

/-- The shape `(3,2,1)`. -/
def shape321 : SP := ⟨[3, 2, 1], by decide, by decide⟩

theorem pf321_fu (E : ℕ → ℕ → ℤ) :
    pfParts E [3, 2, 1] = E 3 2 * E 1 0 - E 3 1 * E 2 0 + E 3 0 * E 2 1 := by
  rw [show pfParts E [3, 2, 1] = pf (fun i j => E (([3, 2, 1, 0] : List ℕ).getD i 0)
    (([3, 2, 1, 0] : List ℕ).getD j 0)) [0, 1, 2, 3] from rfl]
  simp [pf, Fin.sum_univ_succ, List.eraseIdx]
  ring

theorem shape321_sub_fu (m : ℕ) (hm : 3 ≤ m) : shape321.Subset (SP.staircase m) := by
  refine ⟨by simp [SP.len, shape321, SP.staircase]; omega, fun i => ?_⟩
  match i with
  | 0 => rw [staircase_part m 0 (by omega)]; simp [SP.part, shape321]; omega
  | 1 => rw [staircase_part m 1 (by omega)]; simp [SP.part, shape321]; omega
  | 2 => rw [staircase_part m 2 (by omega)]; simp [SP.part, shape321]; omega
  | i + 3 => simp [SP.part, shape321]

theorem soot321_val_fu (m : ℕ) (hm : 3 ≤ m) :
    (SP.sootCard (SP.staircase m) shape321 : ℚ) =
      ((TV_fu m 3 2 * R2_fu m 1 m - TV_fu m 3 1 * R2_fu m 2 m + TV_fu m 2 1 * R2_fu m 3 m : ℤ) : ℚ) / 8 := by
  have h := (cor_closed (SP.staircase m) shape321 (shape321_sub_fu m hm)).1
  have hp : shape321.parts = [3, 2, 1] := rfl
  rw [hp, pf321_fu] at h
  have hR : ∀ a, 1 ≤ a → a ≤ m → (SP.T (SP.staircase m) a 0 : ℤ) * 2 = R2_fu m a m := by
    intro a ha ham
    rw [← R2_fu_eq m a m ha ham (by omega) le_rfl, staircase_trunc_self_fu]
    simp [SP.T]; ring
  rw [← T_val_fu m 3 2 (by norm_num) (by norm_num) hm, ← T_val_fu m 3 1 (by norm_num) (by norm_num) hm,
    ← T_val_fu m 2 1 (by norm_num) (by norm_num) (by omega), ← hR 1 le_rfl (by omega),
    ← hR 2 (by norm_num) (by omega), ← hR 3 (by norm_num) hm]
  have h' : (SP.sootCard (SP.staircase m) shape321 : ℚ) = ((SP.sootCard (SP.staircase m) shape321 : ℤ) : ℚ) := by
    norm_cast
  rw [h', h]
  push_cast; ring

theorem soot321_staircase (m : ℕ) (hm : 3 ≤ m) :
    (SP.sootCard (SP.staircase m) shape321 : ℚ) =
      (m - 2) * (m ^ 5 + 2 * m ^ 4 - 16 * m ^ 3 - 32 * m ^ 2 + 135 * m - 45) / 45 := by
  set P : Polynomial ℚ := Polynomial.C (1 / 45 : ℚ) * ((Polynomial.X - 2) * (Polynomial.X ^ 5 +
    2 * Polynomial.X ^ 4 - 16 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 + 135 * Polynomial.X - 45))
  have hP : P.natDegree ≤ 6 := by simp only [P]; compute_degree
  have key := interp_fu shape321 (by decide) 3 6 rfl rfl P hP
    (fun i hi => by
      rw [soot321_val_fu _ (by omega)]
      interval_cases i
      · rw [show TV_fu (3 + 0) 3 2 * R2_fu (3 + 0) 1 (3 + 0) - TV_fu (3 + 0) 3 1 * R2_fu (3 + 0) 2 (3 + 0) + TV_fu (3 + 0) 2 1 * R2_fu (3 + 0) 3 (3 + 0) = 8 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 1) 3 2 * R2_fu (3 + 1) 1 (3 + 1) - TV_fu (3 + 1) 3 1 * R2_fu (3 + 1) 2 (3 + 1) + TV_fu (3 + 1) 2 1 * R2_fu (3 + 1) 3 (3 + 1) = 176 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 2) 3 2 * R2_fu (3 + 2) 1 (3 + 2) - TV_fu (3 + 2) 3 1 * R2_fu (3 + 2) 2 (3 + 2) + TV_fu (3 + 2) 2 1 * R2_fu (3 + 2) 3 (3 + 2) = 1176 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 3) 3 2 * R2_fu (3 + 3) 1 (3 + 3) - TV_fu (3 + 3) 3 1 * R2_fu (3 + 3) 2 (3 + 3) + TV_fu (3 + 3) 2 1 * R2_fu (3 + 3) 3 (3 + 3) = 4640 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 4) 3 2 * R2_fu (3 + 4) 1 (3 + 4) - TV_fu (3 + 4) 3 1 * R2_fu (3 + 4) 2 (3 + 4) + TV_fu (3 + 4) 2 1 * R2_fu (3 + 4) 3 (3 + 4) = 13736 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 5) 3 2 * R2_fu (3 + 5) 1 (3 + 5) - TV_fu (3 + 5) 3 1 * R2_fu (3 + 5) 2 (3 + 5) + TV_fu (3 + 5) 2 1 * R2_fu (3 + 5) 3 (3 + 5) = 33872 by decide]; simp [P]; norm_num
      · rw [show TV_fu (3 + 6) 3 2 * R2_fu (3 + 6) 1 (3 + 6) - TV_fu (3 + 6) 3 1 * R2_fu (3 + 6) 2 (3 + 6) + TV_fu (3 + 6) 2 1 * R2_fu (3 + 6) 3 (3 + 6) = 73528 by decide]; simp [P]; norm_num) m hm
  rw [← key]; simp [P]; ring


end ShiftedOOF

#print axioms ShiftedOOF.thm_stpoly
#print axioms ShiftedOOF.prop_schroder_c
#print axioms ShiftedOOF.thm_stpoly_binom
#print axioms ShiftedOOF.cmu_top
#print axioms ShiftedOOF.prop_vanish
#print axioms ShiftedOOF.prop_schroder_a
#print axioms ShiftedOOF.prop_schroder_b
#print axioms ShiftedOOF.T21_staircase
#print axioms ShiftedOOF.T43_staircase
#print axioms ShiftedOOF.soot321_staircase
