# ShiftedOOF

A Lean 4 formalization of a note on a positive Okounkov–Olshanski formula for skew shifted shapes.

The note studies the number $g^{\lambda/\mu}$ of standard shifted tableaux of a skew shifted shape $\lambda/\mu$.
Its main formula writes $g^{\lambda/\mu}$ as a sum of products of positive integers over a set
$\mathrm{SOOT}(\lambda/\mu)$ of marked shifted tableaux with a flag condition. The note then counts this set
(Pfaffian and closed formulas, staircases), compares it with excited diagrams of types B and D, and proves a
$q$-analogue.

## Status

The project builds with Lean 4.36.0 and Mathlib v4.36.0. It is not free of `sorry`:

- 32 lemmas, all with names ending in `_cited`, state published results and are left as `sorry`. They are results of
  Ivanov; of Haiman, Serrano, Sagan–Worley, Schensted, Schützenberger and Knuth on insertion algorithms; and of
  Ikeda–Naruse and Naruse–Okada.
- No other declaration contains a `sorry`. Every other statement of the note that is formalized here is proved, either
  outright or from these cited lemmas.

[BLUEPRINT.md](BLUEPRINT.md) lists, for each statement of the note, its Lean name, its file, its status and the cited
lemmas it depends on. It also records the conventions and the definitions that were checked against the note.

| Result | Lean name | Depends on cited lemmas |
|---|---|---|
| Positive formula (Theorem A) | `theorem_A_full` | two of Ivanov |
| Multivariate version (Theorem B) | `theorem_B` | four of Ivanov |
| Pfaffian for the number of terms | `thm_pf`, `cor_pf` | none |
| Closed formula for the number of terms | `cor_closed` | none |
| Staircases: polynomiality | `thm_stpoly` | none |
| Bridge to excited diagrams of types B and D | `thm_bridge` | Ivanov, Ikeda–Naruse, Naruse–Okada |
| Injection of type B excited diagrams, cases of equality | `thm_EBSOOT`, `thm_equality` | insertion results |
| Injection by shifted evacuation | `thm_evac` | insertion results |
| $q$-analogue and its multivariate form | `thm_q`, `thm_qmulti` | one of Ikeda–Naruse |

## Build

```
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The build reports each remaining `sorry` as a warning
``declaration uses `sorry` ``.

## Files

| File | Contents |
|---|---|
| `Basic.lean` | strict partitions, shifted diagrams in (row, content) coordinates, hooks |
| `TheoremA.lean`, `RowLemma.lean` | marked shifted tableaux, the row lemma, Theorem A in conditional form |
| `Ivanov.lean` | factorial Schur $P$-functions, the cited results of Ivanov, Theorem A |
| `MultiVar.lean`, `HookRows.lean` | Theorem B, shifted hooks row by row |
| `PfaffianAlg.lean`, `Pfaffian.lean` | Pfaffians, the lattice-path model, the Pfaffian theorem |
| `ClosedFormula.lean` | one-row and two-row counts, the closed formula |
| `Staircase.lean` | Schröder numbers, polynomiality for staircases |
| `Excited.lean` | excited diagrams of types B and D, the bridge theorem |
| `Insertion.lean` | computable algorithms: mixed insertion, Schensted insertion, shifted jeu de taquin, evacuation |
| `Phi.lean` | the injection $\Phi$, the cases of equality, shifted evacuation |
| `Further.lean` | bounds, the image of $\Phi$, canonical tableaux, reverse excited diagrams, type D |
| `QAnalogue.lean` | the $q$-analogue and its content-multivariate form |

The note itself (`claims_AB.tex` in `BLUEPRINT.md`) and the audit report mentioned there are not part of this
repository.
