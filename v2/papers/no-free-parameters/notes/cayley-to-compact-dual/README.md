# From yes and no to the compact dual

**How arithmetic and geometry emerge from a table of comparisons**

Karl J. Kreder III, working paper, December 11, 2026

The opening table and its bipartite graph show the same eight incidences. Changing the entry at (A,w) closes a four-edge cycle. The first three pages explain how the stated requirements rule out that change and constrain the dimension. The full marked relation and the requirements are essential. The five-by-five example alone cannot determine the result.

Sections 4–7 construct the grid, the Cayley tables of addition and multiplication, and the completed axis. Section 8 singles out the two solutions of x² = x and uses them to encode truth. Sections 9–11 return to the original headings. The indicator, pairing, scalar observation and point output answer different questions.

| Pair | Mark | Statement | Indicator | Pairing | Positive observation | Point |
| --- | --- | --- | --- | --- | --- | --- |
| (P,u) | ● | True | 1 | −1 | 0 | (0,0) |
| (P,e) | ○ | False | 0 | 2 | 27 | (27,0) |

Section 12 illustrates the projective completion and the ball in a real slice. Sections 13–14 carry the labels through one turn and compare the recovered table with the original. Five appendices explain the requirements, the pairing and observation tests, analytic reconstruction and duality, proof checking on points, and the Lean companion.

## Build the paper

The repository PDF is `v2/output/pdf/cayley-to-compact-dual.pdf`. Run both passes in the source directory using a TeX Live installation with newpx, Source Sans Pro and the packages in `main.tex`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=cayley-to-compact-dual main.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=cayley-to-compact-dual main.tex
```

All twelve vector figures are included. Rebuilding the paper needs neither Lean nor Python. The optional figure generator uses ReportLab with its Vera fonts. It reads the same exact values as the example checks.

```sh
python3 -B check_examples.py
python3 -B figures.py
```

The example check uses the Python standard library and exact fractions. It verifies all 25 entries, the eight edges, the four-cycle created by the single change, all four NAND cases, the pairing and cubic in a real slice, the quarter turn, recovery of the marks and the signed area calculation. Poles and complex conjugation in the general case are addressed in the formal companion.

| File | Role |
| --- | --- |
| `main.tex` | Page layout, bookmarks and manuscript order |
| `recovery.tex` | Sections 1–3, the datum, the first two patterns and the conditional dimension argument |
| `coordinates.tex` | Sections 4–7, grid labels, Cayley tables and scalar completion |
| `truth.tex` | Section 8, the indicator and two-element NAND table |
| `readings.tex` | Sections 9–12, the pairing, the triangle, operations on points and compact duality |
| `return.tex` | Sections 13–14, the moving frame, exact return and marked uniqueness |
| `technical.tex` | Appendices A–C on the hypotheses, calculation and analytic interpretation |
| `logic.tex` | Appendix D on combining tests and checking a two-step point script |
| `verification.tex` | Appendix E on the formal results and their scope |

## Run the Lean companion

The formal companion uses Python 3.9 or later, Elan with `leanprover/lean4:v4.29.1` and the separate compiled `concise-ch2-cp2` project. The external project and its build artifacts are not bundled with the manuscript. In the original repository layout, run `python3 -B verify.py` in this folder. From an extracted archive specify the location of the compiled project.

```sh
CONCISE_CH2_CP2=/path/to/concise-ch2-cp2 python3 -B verify.py
```

The script pins the SHA-256 digest of each of five checkpoint manifests, checks the source, artifact and build receipt of 138 modules in these checkpoints, runs Lean with warnings treated as errors, and compares the output with `axioms.txt`. It uses the existing compiled dependencies. Of 42 reported declarations, 20 have empty axiom lists. The other 22 list only `propext`, `Classical.choice` and `Quot.sound`.

The companion treats rows and columns as separate vertex types. `fourCycle_iff_box` proves the equivalence of a four-edge cycle and a filled rectangle for any relation. `noFourCycle` excludes such cycles under the three requirements. The reports for `Three.idempotent_iff` and `Three.gate` cover the arithmetic used in Section 8.

The other table results in `Check.lean` are `fixedValueNoFork`, `fixedValueNoPressure`, `positiveZero`, `negativeZero` and `observedCollision`. The first two rule out marking a fixed result in any table with right cancellation. The last three concern the first operation of an accepted pair. On the full chart the negative zero test negates the first input and uses the convention that the inverse of zero is zero. The analytic ball is a subsequent restriction.

## Formal sources

These directories are relative to `concise-ch2-cp2/verification`. The last column lists the relevant modules with the `.lean` suffix omitted. The first five directories supply the pinned checkpoints. The last provides earlier definitions.

| Directory | Content | Modules |
| --- | --- | --- |
| `work-native-incidence-steps` | Grid motions, slides, missing value and observations | NativeStepTransfer, NativeStepReflection, NativeStepMark, NativeStepPoleSlides, NativeStepPoleRecovery, NativeStepPoleControl, NativeStepRigidity, NativeStepSolution |
| `work-native-intrinsic-recovery` | Fork, repairs, omissions, marked chart and histories | NativeLocalFork, NativeLocalTable, NativeLocalMeaning, NativeLocalDirect, NativeLocalIndependence, NativeLocalSolution |
| `work-native-polar-laws` | Arithmetic, the chord proof, imaginary marks and rigidity | NativePolarDrawing, NativePolarEdge, NativePolarMarkPair, NativePolarRelabel, NativePolarLawSolution |
| `work-native-polar-positivity` | Three implications, finite positivity and logic | NativePositivePressure, NativePositiveFiniteBounds, NativePositiveGate, NativePositiveFixed, NativePositiveSolution |
| `work-native-point-checker` | Point scripts and equivalence of the strengthened system | NativeCheckerLanguage, NativeCheckerReach, NativeCheckerRepair, NativeCheckerSolution |
| `work-native-joint-replay` | Grid, limits and finite triangle tests | NativeReplayPencil, NativeReplayPointTests, NativeReplayOutputLanguage, NativeReplayOutputTriangle |

The formal implications require the specified marked relation, geometric conditions and, for the kernel output, observation tests. The connection to the original datum, the projective completion and the analytic computations in Appendix C are mathematical exposition. The previous edition remains at `../incidence-to-compact-dual/`.
