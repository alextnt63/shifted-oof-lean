# Blueprint: `claims_AB.tex` → Lean

Synced with the note as of 2026-12-08 (2267 lines). Build: `lake build` in this folder (Lean 4.36.0,
Mathlib v4.36.0). The build lists every remaining `sorry` as `declaration uses 'sorry'`.

**Rule for filling in proofs:** do not change a statement or a shared definition without updating
this table. All files use the definitions in `Basic.lean`, `TheoremA.lean` and `Insertion.lean`, so a
proof dropped into any `sorry` is usable by everything downstream.

Status: ✅ proved · 🔗 proved from other statements (inherits their `sorry`s) · ⬜ `sorry` ·
📚 cited result, `sorry` until formalized.

**State 2026-12-08.** Every `sorry` in the project is inside a lemma named `*_cited` (32 lemmas: Ivanov 6,
Phi 14, Further 9, Excited 2, QAnalogue 1; the Ishikawa–Wakayama step of `ClosedFormula` was
proved on 2026-12-08, after the audit of the then 33 lemmas); no ⬜ rows remain. Checked on the merged
branch by a full `lake build` and a dependency trace (which `sorry` declarations each theorem uses).
The cited statements were sanity-checked on small cases.

**Audit of the 33 cited lemmas (2026-12-08, separate session; report `audit_33_cited_lemmas.md` in the
note's folder, not in this repository).** Outcome as reported: 32 statements correct, including the edge cases (`∅`,
characteristic, signs); one false, `haiman_rect_Pws_cited`, because `IsSYTord` does not force a partition
shape (`l = [1, 2]`, `Q = [[1], [2, 3]]`). It is fixed in commit `92bae03` by the hypotheses
`l.Pairwise (· ≥ ·)` and positive parts; `IsSYTord` itself is unchanged. In addition, `in13_thm91_cited`
was compared with the source (arXiv:1112.5223, §§2.1, 6.1, 9.1) and is now stated in the form of the
source, and the reference for `g_formula_cited` was confirmed.

**Note edits of 2026-12-08** (`claims_AB.tex`). The five statements that had to be made
precise in Lean are now explicit in the note; none of them was wrong there, the conditions were implicit.
- `eq_tab`: the ground field `𝕜` has characteristic `0` (Setup); the definition of `P_{μ;a}` divides by
  `(n-ℓ)!`, and (eq:tab) cancels `2^{ℓ(μ)}`.
- `InSOOT`, empty shape: `μ = ∅` and `λ = ∅` are allowed, `MST_P(∅, n)` and `SOOT(λ/∅)` consist of the
  empty tableau (Setup).
- `lem_bij`: the vertices of `Γ_n` have height in `{1, …, n}`, so `1 ≤ y_i ≤ n` (path model, Lemma bij).
- `lem_weightclass`: weights are vectors in `ℤ_{≥0}^n`, indexed by `1 ≤ k ≤ n`.
- `lem_collapse`: `μ` strict is in the statement, and the proof says where it is used (columns of a
  shifted diagram have no gaps).
- Lemma (GBvalue): the passage from [IN13, (9.2)] (identity of rational functions, symmetrized `GP`) to
  the value at a point in the injective-map form is written out; in Lean it is `in13_thm91_point_q`.


## Conventions
- Strict partition `SP`: list of parts; rows 0-based, `la.part i = λ_{i+1}`;
  `la.f c = #{r : λ_r > c}` as a card of row indices.
- Cells `(i, t)` = (row, content); paper cell `(i+1, i+1+t)`. Below `(i,t)`: `(i+1, t-1)`. Diagonal
  step `(i,t) → (i+1,t)` keeps the content.
- Letters in fillings: `(k, p) : Fin n × Bool` is `(k+1)'` if `p`, else `k+1`. In list tableaux
  (`STab`): `(k, p) : ℕ × Bool` with `k` itself.
- `a k` = paper `a_k` (`k ≥ 1`); `astar k = k - 1`.
- `pf A l`: Pfaffian by expansion along the first index; `pfParts` pads odd length with `0`.
- List tableaux ↔ fillings: `toFilling`, `ofFilling`; membership `InMSTP`, `InSOOT`.

## Algorithms (`Insertion.lean`) — concrete, computable
Ported from the note's Python scripts and **cross-checked against them**: all permutations of length
≤ 6 and all words over `{1,2,3}` of length ≤ 5 (1236 cases, `P_mix`, `Q_mix`, `P_RSK`), plus the
example of Remark (rem:evac): `μ = (3,1)`, `S = 123/3` gives `Φ(S) = 113/2`, `E(S) = 112/3`,
`E(E(S)) = S`.
- `standardize`, `readingWord`, `revComp` (`w̄`), `superstandard` (`U_μ`, `U^o_μ`), `IsC1`.
- `mixedPQ`, `Pmix`, `Qmix`: Haiman's shifted mixed insertion, words via standardization.
- `rskPQ`, `Prsk`, `Qrsk`: Schensted row insertion.
- `evacA`: ordinary evacuation, **defined by Schützenberger's characterization**
  `evac_A(Y) = P_RSK(w̄(Y))` (checked 2026-12-08, see "Definitions" below).
- `slide`, `rectify`: shifted jeu de taquin; `shiftedEvac` (`E`), `IsCanonical`, `fOff` (`f(T)`).

## Map

| Paper | Lean name | File | Status | Uses |
|---|---|---|---|---|
| (I1) Ivanov Thm 4.3/Cor 4.4 | `ivanov_Q_tab_cited` | Ivanov | 📚 | with `[CharZero R]` and `a 1 = 0` (false without either) |
| (eq:tab) | `eq_tab` | Ivanov | 🔗 | `ivanov_Q_tab_cited`; `Qpoly_eq_two_pow_mul_Ppoly`. Statement fixed 2026-12: `[CharZero R]` (false over `ZMod 2`, `n = 3`, `μ = (1)`) |
| symmetry of `P_{μ;a}` | `ppoly_symm` | Ivanov | 🔗 | `eq_tab` over `Frac ℤ[a_2, a_3, …]`, then specialization; only `ivanov_Q_tab_cited` |
| (I2) | `ivanov_vanish_cited`, `ivanov_diag_cited` | Ivanov | 📚 | |
| (I3) Pieri | `ivanov_pieri_cited` | Ivanov | 📚 | |
| (I4) | `ivanov_I4_cited` | Ivanov | 📚 | |
| formula for `g^λ` | `g_formula_cited` | Ivanov | 📚 | Macdonald III.8 Ex. 12, formula (2), p. 267; Thrall 1952. Example number and page confirmed 2026-12-08 through two independent citations (Pragacz, arXiv:math/9907092; Adin–Roichman, arXiv:1011.0366, Prop. 2.2), not from the book itself |
| Lemma (row lemma) | `row_lemma` | RowLemma | ✅ | |
| Remark (flag) | `flag_remark` | RowLemma | ✅ | |
| Theorem A, conditional | `theorem_A` | TheoremA | ✅ | `row_lemma` |
| **Theorem A** | `theorem_A_full` | Ivanov | 🔗 | `theorem_A`, `ppoly_symm`; only `ivanov_Q_tab_cited`, `ivanov_I4_cited` |
| Prop. (hooks) | `prop_hooks` | MultiVar | ✅ | `HookRows` (row-wise hooks) |
| **Theorem B** | `theorem_B` | MultiVar | 🔗 | only `ivanov_Q_tab_cited`, `ivanov_vanish_cited`, `ivanov_diag_cited`, `ivanov_pieri_cited`; helpers `*_B` |
| factors of Thm B ≠ 0 | `numB_factor_ne_zero` | MultiVar | ✅ | |
| Theorem (Pfaffian) | `thm_pf` | Pfaffian | ✅ | `lem_bij`, tail-swap cancellation `PathPf.bad_sum_zero_pf` (Stembridge/LGV, proved here), minor summation `pf_Qf_pf` (PfaffianAlg) |
| `W(flag) = |SOOT|` | `W_flag_eq_soot` | Pfaffian | ✅ | `flag_remark`, `rowOf` |
| Cor. (cor:pf) | `cor_pf` | Pfaffian | ✅ | `thm_pf`, `W_flag_eq_soot`, `soot_zero_card` |
| Lemmas onerow, noncross | `lem_onerow`, `lem_noncross` | Pfaffian | ✅ | helpers in `OneRow`, `NonCross` (Pfaffian) |
| Lemma bij | `lem_bij` | Pfaffian | ✅ | `PathPf.lem_bij_pf`, `bij_core_pf`. Statement fixed 2026-12: paths start at height `1 ≤ y_i` (`Step.next` allows `H` at height 0; counterexample `μ = (1)`, `n = 1`) |
| Remark (explicit entries) | `W_explicit` | Pfaffian | ✅ | path model |
| Prop. (tworow) | `prop_tworow` | ClosedFormula | ✅ | `lem_firstrow`, `tworow_sum` |
| Lemma (firstrow) | `lem_firstrow` | ClosedFormula | ✅ | `flag_remark`, `col_up`, `lt_part_iff_le_f` |
| Thm (onerow) | `thm_onerow` | ClosedFormula | ✅ | `OneRow.main_rec` (generating series), Cramer's rule |
| Cor. (onerow) | `cor_onerow` | ClosedFormula | ✅ | `thm_onerow`, `lem_firstrow`, `OneRow.soot_row_card` |
| Cor. (tworow) | `cor_tworow` | ClosedFormula | ✅ | `W_explicit` |
| Cor. (closed) | `cor_closed` | ClosedFormula | ✅ | `cor_pf` (Pfaffian form); `cor_closed_minor` (minor form) |
| Cor. (closed), minor form | `cor_closed_minor` | ClosedFormula | ✅ | `cor_pf`, `Xmat_entry_cf` (`T = -Xᵀ J X` from `cor_tworow`, phantom column), `minor_sum_tridiag_cf` |
| Ishikawa–Wakayama minor summation for the skew tridiagonal `J` | `minor_sum_tridiag_cf` | ClosedFormula | ✅ | no citation: `J = Lᵀ K L` with the sign kernel `K` (`kernel_cf`), `pf_Qf_pf`, alternation of `lam_cf`, `pf_Jt_sorted_cf` (`Pf(J_S) = [S` splits into consecutive pairs`]`), `alt_sum_det_cf` |
| Prop. (schroder) (a)(b) | `prop_schroder_a/b` | Staircase | ✅ | `prop_schroder_c`, `lem_firstrow` |
| Prop. (schroder) (c), reflection | `prop_schroder_c` | Staircase | ✅ | `Mult_pascal`, `Gpaths` (first-step recursion) |
| **Thm (stpoly)**, binomial form | `thm_stpoly_binom` | Staircase | ✅ | `soot_all_cells`, `stair_fiber_card` (relabelling bijection) |
| `c_μ(|μ|) = 2^{|μ|-ℓ} g^μ` | `cmu_top` | Staircase | ✅ | bijection with `SYT(μ) ×` off-diagonal marks (`cellEquiv`, `card_offdiag`) |
| Thm (stpoly), polynomial form | `thm_stpoly` | Staircase | ✅ | `thm_stpoly_binom`, `cmu_top`, `g_pos` |
| vanishing at `μ_1 - 1` | `prop_vanish` | Staircase | ✅ | `thm_stpoly` |
| explicit `T_{a,b}(δ_m)`, `(3,2,1)` | `T21_staircase` … `soot321_staircase` | Staircase | ✅ | interpolation through `thm_stpoly` (`interp_fu`), `cor_tworow`, `cor_pf` |
| Prop. (bounds) (a) | `prop_bounds_a` | Further | 🔗 | `theorem_A_full` (only `ivanov_Q_tab_cited`, `ivanov_I4_cited`) |
| Prop. (bounds) (b) | `prop_bounds_b` | Further | 🔗 | squeeze from `theorem_A_full` and the fibres of `thm_stpoly`; second limit `bounds_b_second_fu` ✅ |
| stability of `P` | `ppoly_stable` | Ivanov | ✅ | sign-reversing involution |
| Thm (bridge) | `thm_bridge` | Excited | 🔗 | `theorem_B`, `ppoly_stable`; `ikedaNaruse_localization_cited`, `naruseOkada_skewHook_cited` 📚 |
| Prop. (EDEB) | `prop_EDEB` | Excited | ✅ | array encoding (definition) |
| Lemma (diag) (a), (b) | `lem_diag_a`, `lem_diag_b` | Excited | ✅ | `Row.unprimed_of_eq` |
| Lemma (inC1) | `lem_inC1` | Phi | ✅ | `st_lt`, `letter` (helpers in Phi) |
| Lemma (Q) | `lem_Q` | Phi | 🔗 | steps 1, 3 proved (`Prsk_inv_C1_eb`, `rect_superstandard_eb`); `haiman_Qmix_rectification_cited`, `schensted_reverse_cited` 📚 |
| Lemma (trunc) | `lem_trunc` | Phi | ✅ | direct proof, no citation: `step_valid_eb`, `step_sim_eb`, `fold_sim_eb`, `st_filter'_eb` (helpers in Phi) |
| **Thm (EBSOOT)** | `thm_EBSOOT_phi` | Phi | 🔗 | `lem_inC1`, `lem_Q`, `lem_trunc`, `lem_firstrow`, `MixEv.mix_unique_ev`; `serrano_firstrow_hook_cited`, `haiman_Pmix_semistandard_cited`, `haiman_prop3_2_std_cited`, `haiman_rem3_6_injective_cited` 📚 |
| **Thm (EBSOOT)**, counting | `thm_EBSOOT` | Phi | 🔗 | `thm_EBSOOT_phi`, `prop_EDEB` |
| Lemma (weightclass) | `lem_weightclass` | Phi | 🔗 | `weight_PhiRows_eb` (from `lem_trunc`), `weightclass_strict_eb`, `thm_EBSOOT_phi`. Statement fixed 2026-12: weight condition on `F` only for `1 ≤ k ≤ n` (for all `k` it failed at `λ = μ = (1)`) |
| Lemma (ground) | `lem_ground` | Phi | 🔗 | `lem_inC1`, `lem_Q`, `lem_trunc`, `shape_Pmix_eb` |
| Lemma (eqlen), (rowsforced) | `lem_eqlen`, `lem_rowsforced` | Phi | ✅ | `row_chain`, `col_chain`, `wtL_arrayRows` (helpers in Phi) |
| Prop. (soot1) | `prop_soot1` | Phi | ✅ | `lem_diag_a/b`, `lem_firstrow`, explicit tableau `sootOne` |
| Thm (strict) | `thm_strict` | Phi | 🔗 | explicit `T_0` and the paper's tableaux; no `sorry` of its own; cited lemmas via `thm_EBSOOT_phi` |
| **Thm (equality)** | `thm_equality` | Phi | 🔗 | `thm_strict`, `prop_soot1`, `thm_EBSOOT` |
| Remark (gap): `u(T)` exists | `umix_exists` | Phi | 🔗 | `haiman_serrano_mixed_surjective_cited` 📚 |
| Prop. (complement) | `prop_complement` | Phi | 🔗 | `lem_Q`; `haiman_prop3_2_std_cited`, `haiman_rem3_6_injective_cited` 📚 |
| Prop. (typeA) | `prop_typeA` | Phi | 🔗 | `lem_Q`, `TypeAEv.*_ev`; `schutzenberger_evacA_involution_cited`, `haiman_Pmix_semistandard_cited`, `schensted_Prsk_standardize_cited`, `schensted_Prsk_semistandard_cited`, `schensted_symmetry_cited` 📚 |
| Lemma (canon) | `lem_canon` | Phi | ✅ | `lem_diag_a/b`, `lem_firstrow` (helpers `CanonEv.*_ev` in Phi); full (b): single mark change `flip_ev`, unique canonical form, `|X| = ∑ 2^f` for closed `X` |
| Lemma (evacinv) | `lem_evacinv` | Phi | 🔗 | Steps 1–3 proved (`EvInvEv.*_ev`); `haiman_prop8_7_evStd_cited`, `haiman_jdt_admissible_cited` 📚 |
| Lemma (hook) | `lem_hook` | Phi | 🔗 | `HookEv.bound_step_ev`, `rect_step_ev`; `serrano_firstrow_hook_cited`, `HookEv.sagan_worley_rect_shape_cited` 📚 |
| **Thm (evac)** | `thm_evac` | Phi | 🔗 | `lem_evacinv`, `lem_hook`, `lem_canon`, `lem_firstrow` (helpers `EvacEv.*_ev`) |
| Lemma (U) | `lem_U` | Further | 🔗 | Worley–Sagan insertion defined; `sagan_worley_Pws_std_cited`, `haiman_rect_Pws_cited`, `haiman_Pws_reading_cited`, `haiman_Pws_restrict_cited`, `haiman_serrano_hook_cited` 📚 |
| Prop. (phiimage) | `prop_phiimage` | Further | 🔗 | `prop_typeA`, `prop_complement`, `lem_Q`, `lem_U`; `schensted_Qrsk_syt_cited`, `knuth_rsk_inj_cited`, `schensted_Qrsk_standardize_cited`, `haiman_Qmix_rect_cited` 📚 |
| Thm (caneq) | `thm_caneq` | Further | 🔗 | `thm_evac`, `lem_evacinv`, `prop_soot1`, `lem_eqlen` |
| Prop. (REB) | `prop_REB` | Further | ✅ | `lem_diag_b`, `cd_le_iff_fu` |
| Prop. (typeD) | `prop_typeD` | Further | 🔗 | (a), (b) ✅ as `typeD_a_fu`, `typeD_b_fu`; (c) uses `thm_EBSOOT`, `thm_equality` |
| exponents ≥ 0 on SOOT | `soot_exponents_nonneg` | QAnalogue | ✅ | `row_lemma` |
| Thm (q), SOOT collapse | `thm_q_collapse` | QAnalogue | ✅ | |
| **Thm (q)** | `thm_q` | QAnalogue | 🔗 | `lem_GBvalue`, `lem_point`, `lem_rpprec`; only `in13_thm91_cited` 📚 |
| Lemma (collapse) | `lem_collapse` | QAnalogue | ✅ | `fiber_iff_q`, `exists_max_q`, `collapse_shifted_q`. Statement fixed 2026-12: shifted-shape hypothesis `hsh` added (false for arbitrary `μf`, e.g. `[3, 0, 1]`, `n = 2`) |
| Lemma (GBvalue) | `lem_GBvalue` | QAnalogue | 🔗 | `lem_collapse`, `in13_thm91_point_q`; only `in13_thm91_cited` 📚 |
| [IN13, Thm 9.1, type B, (9.2)] with (6.1), Def. 2.1 | `in13_thm91_cited` | QAnalogue | 📚 | form of the source: identity in `ℚ(β, x_1..x_n, b_1, b_2, …)` (`KField n`) for the symmetrized `GPsym` (`1/(n-r)! ∑_{w ∈ S_n}`), tableaux `𝒯''(μ)` = `IsSetValued`, weights `x_a ⊕ b_{j-i}`, `x_a ⊖ b_{j-i}`, `b_0 = 0` |
| [IN13, Def. 2.1] = injective-map form | `GPsym_eq_GPt_q` | QAnalogue | ✅ | `card_permRestrict_fiber_q` (each injective map is the restriction of `(n-r)!` permutations), `sum_permRestrict_q`; needs `CharZero` |
| [IN13, Thm 9.1] at a point of a field of characteristic 0 | `in13_thm91_point_q` | QAnalogue | 🔗 | `in13_thm91_cited`; specialization through the localization of `ℚ[x, b, β]` at the kernel of the evaluation (`kEval`, `GPsymR`, `svSumR`, `map_GPsymR_q`, `map_svSumR_q`), then `GPsym_eq_GPt_q`. Hypotheses: `b 1 = 0`, `x` injective, `1 + β b_k ≠ 0` |
| Lemma (Kchev) | `lem_Kchev` | QAnalogue | ✅ | `kchev_field_q`: the paper's direct proof (Lagrange interpolation; needs `β ≠ 0`, `2 + β x_i ≠ 0`) |
| Lemma (point) | `lem_point` | QAnalogue | ✅ | `lem_Kchev` |
| Lemma (rpprec) | `lem_rpprec` | QAnalogue | ✅ | |
| Corollary after Thm (q) | `cor_q` | QAnalogue | ✅ | `lem_point` |
| Lemma (hookrows) | `lem_hookrows` | QAnalogue | ✅ | `HookRows` |
| **Thm (qmulti)** | `thm_qmulti` | QAnalogue | 🔗 | multivariate point lemma, GBvalue, rpprec in `Frac ℚ[[t_0, t_1, …]]`; only `in13_thm91_cited` 📚 |

Not stated as theorems: the zigzag table (§8.4, data only); Remarks (moves), (typeAback).

## Definitions to double-check against the paper
- `IsMSTP` (TheoremA.lean), `hookCells` (Basic.lean): (row, content) coordinates.
- `InSOOT` (Phi.lean): the filling condition is `∀ hn : 0 < la.len, …`, so the empty tableau lies
  in `SOOT(∅/∅)` (`inSOOT_empty`); the earlier `∃ hn` form made `thm_EBSOOT_phi`, `lem_canon`,
  `thm_evac` false at `λ = μ = ∅`. `InMSTP` still has `∃ hn : 0 < n`; it only occurs in hypotheses,
  where `n = 0` is vacuous.
- `hB` (Excited.lean): now the explicit formula of §7, `z[J-r, λ_I-1]` for `J > ℓ(λ)`.
- `EB`/`ED`: Konvalinka's array encoding taken as the definition. Checked 2026-12-08 against the
  definition by moves (elementary excitations of types I and II as in [IN13, §9.2], inside `λ`): the
  arrays of `IsBArray`, and those with even diagonal entries, give exactly the excited diagrams, and
  array ↦ diagram is injective; all 861 pairs `μ ⊆ λ` with `|λ| ≤ 11`, `μ = ∅` and `μ = λ` included
  (`lean_definitions_check.py` in the note's folder). Not proved in Lean.
- `evacA`: defined via Schützenberger's characterization, not by jeu de taquin. The note uses
  `evac_A` only through this characterization (Remark (rem:gap)(ii), proof of Prop. (prop:typeA)), so
  no statement depends on the choice. Checked 2026-12-08 against evacuation by jeu de taquin on the
  standardization: equal on all 9502 semistandard tableaux with at most 7 cells and entries in `[n]`,
  `ℓ ≤ n ≤ ℓ + 2` (same script). Not proved in Lean.
- `ISet` (`I_T(u)`): via the least replaceable letter `m_T(u)`.
- `Rt`, `rppL`: generating functions by coefficients (finite counts).
- `schr`: first-step recursion, checked by `#eval` against the Schröder table.

## Not yet in Lean
Exactly the 32 `*_cited` lemmas (every lemma with this suffix is a `sorry`; `Further.lean` has two
proved aliases of cited lemmas of `Phi.lean`, named `schutzenberger_evacA_invol_fu` and
`schensted_Prsk_ssyt_fu`). By source:
- Ivanov (I1)–(I4) and the formula for `g^λ`.
- Haiman, Serrano, Sagan–Worley, Schensted, Schützenberger, Knuth: facts on mixed, Worley–Sagan and
  Schensted insertion (used inside the §7 and §8.1 proofs).
- Ikeda–Naruse localization (2009) and Naruse–Okada Cor. 5.4 for Thm (bridge); Ikeda–Naruse Thm 9.1
  (2013) for Thm (q), Thm (qmulti).

No longer in this list: Stembridge's Pfaffian theorem (the needed case is proved in `Pfaffian.lean`,
`thm_pf`), the `K`-Chevalley rule (`lem_Kchev`), and the recursion of Naruse–Okada Thm 5.2
(`lem_rpprec`).
