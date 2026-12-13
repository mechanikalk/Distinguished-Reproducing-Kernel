# From the datum to the compact dual

**The recovery of geometry from incidence**

Karl J. Kreder III, working paper, December 11, 2026

The thirteen-page main argument uses the three geometric implications in `NativePositivePressure.lean`. They characterize the same marked solutions as the earlier three repairs. The paper first rules out every complex dimension except two for a bijective realization. It then explains how the grid and limit conditions give such a realization. The comparison with four proposed families is separate in Appendix F.

The marked relation and the three implications are additional inputs to the datum. The cubic requires the observation tests. The formal negative observation uses a total inverse over the full algebraic chart. The open ball, projective completion, analytic reconstruction, curvature comparison and fixed-sign interpretation of the event are discussed in the paper.

## Build the paper

From this directory, run both passes with TeX Live including newpx, Source Sans Pro, bookmark and the other packages listed in `main.tex`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=incidence-to-compact-dual main.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=incidence-to-compact-dual main.tex
```

The five vector figures are included. Optional regeneration uses `python3 -B figures.py` with ReportLab and its Vera fonts. The paper builds independently of Lean. The repository copy of the PDF is `v2/output/pdf/incidence-to-compact-dual.pdf`.

| File | Contents |
| --- | --- |
| `main.tex` | Document structure, typography and navigation |
| `recovery.tex` | Sections 1–5, from exact return to the dimension test |
| `coordinates.tex` | Sections 6–8, from incidence to coordinates, arithmetic and completion |
| `readings.tex` | Sections 9–11, the two measurements, the cubic and the dual spaces |
| `return.tex` | Sections 12–13, the four-step history and the uniqueness claim |
| `technical.tex` | Appendices A–D, the equivalent repairs, finite triangle, analysis, storage and recovery of rules |
| `comparisons.tex` | Appendices E–F, the independent symmetry argument and comparison of families |
| `verification.tex` | Appendix G, the guide to the formal results |

## Check the formal argument

The companion needs Python 3.9 or newer, Elan with `leanprover/lean4:v4.29.1` installed, and the separate `concise-ch2-cp2` checkout with the recorded Lean modules, compiled dependencies and build receipts. Those external modules are not redistributed in this archive. In the original repository layout, run `python3 -B verify.py` from the paper directory. From an extracted archive, point the script at that checkout.

```sh
CONCISE_CH2_CP2=/path/to/concise-ch2-cp2 python3 -B verify.py
```

The script checks source, artifact and build-result hashes for modules in each of the four local checkpoint manifests. It runs Lean on `Check.lean` with warnings treated as errors and compares the 30 axiom reports against `axioms.txt`. Eleven reports are empty. The other nineteen list only `propext`, `Classical.choice` and `Quot.sound`. This is a check of the companion against existing builds. The project supplies its own entrypoint and rebuild scripts for the checkpoints.

The eight declarations in the paper's companion are `recovery`, `shape`, `dimension`, `chart`, `realization`, `incidence`, `exactDimension` and `observedFormula`. The last one assumes a pair of observations in successive frames and computes the first output. The imported results include existence of both observations for the given signs and uniqueness of the marked identification.

## Where the results come from

All paths in this table are relative to `concise-ch2-cp2/verification/`. Names in the last column are Lean source files with the `.lean` suffix omitted.

| Directory | Role | Relevant modules |
| --- | --- | --- |
| `work-native-incidence-steps` | Earlier two-list argument, elementary grid operations, sparse limits, slides and recovery of the missing value | NativeStepJoint, NativeStepTransfer, NativeStepReflection, NativeStepMark, NativeStepSparse, NativeStepPoleSlides, NativeStepPoleRecovery, NativeStepPoleControl, NativeStepRigidity, NativeStepSolution |
| `work-native-intrinsic-recovery` | Fork construction, seventeen statements, three repairs, omission examples, marked chart, stored history and family selection | NativeLocalFork, NativeLocalTable, NativeLocalMeaning, NativeLocalDirect, NativeLocalIndependence, NativeLocalFactor, NativeLocalSolution, NativeLocalSelection |
| `work-native-polar-laws` | Arithmetic, two orientations, signed domains, marked uniqueness and the twenty statements | NativePolarDrawing, NativePolarMarkPair, NativePolarDomains, NativePolarMembership, NativePolarRelabel, NativePolarLawSolution |
| `work-native-polar-positivity` | Three geometric implications, finite positivity, logical tests and certificates at successive stages | NativePositivePressure, NativePositiveFiniteBounds, NativePositiveGate, NativePositiveSaturate, NativePositiveReflection, NativePositiveFixed, NativePositiveSolution |
| `work-native-joint-replay` | Earlier definitions used in Sections 3, 8 and 10 and Appendices A and B | NativeReplayPencil, NativeReplayPointTests, NativeReplayOutputLanguage, NativeReplayOutputTriangle |

The four checkpoint.json files used for the companion had the following SHA-256 digests.

```text
9c277415d92fa1679cd0e883e4122902408295f1e375c3ddb50f9daef74d76cf  work-native-incidence-steps/checkpoint.json
953d6dfa2409e1d489db3288d3e13fdc5f25e03619fbf6e32bcb660829521c4e  work-native-intrinsic-recovery/checkpoint.json
765357bcb5f9838bb8d5dcc0a5005a2a84b304920146b4749de98a9627d9bcf7  work-native-polar-laws/checkpoint.json
4d918c5553515c49afe0f75b106329bb7010b95e5a2dae1c4a89d70b26236bc5  work-native-polar-positivity/checkpoint.json
```

The other explanatory editions remain in the sibling directories `datum-to-compact-dual` and `selection-by-symmetry`.
