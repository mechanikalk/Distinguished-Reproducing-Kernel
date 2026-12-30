# The Distinguished Reproducing Kernel

**Lean supplement 1.0** · Karl J. Kreder III · *Exact return under repeated evaluation*

This archive accompanies Appendix C of the 37-page article. It contains the selection theorem, the eight general results listed below, their closed examples and the declarations those proofs use. Everything required for replay apart from Python, the indicated Lean distribution and standard system utilities is here.

## A short reading route

1. Read [the input and observation](DEFINITIONS.md). The data are a type of positions, a relation, an occupied entry and the two laws of §2. The input stops before the conclusion `(∃ e, Q e e) ∧ …` in [polar_select](proof/Selection.lean#L29).
2. Look at the two equivalences in that theorem. At a fixed unit they test both graphs together. The observation of §6 fixes their ordering. [polar_recover](proof/Selection.lean#L17) gives the return to the three input clauses. [polar_closed](proof/Selection.lean#L78) supplies an instance.
3. Compare [the matches](proof/ArrowMeasurements.lean#L296) with [the replacement](proof/ArrowPaired.lean#L297). Matching uses every equal diagonal in the open ball. A replacement contains only outputs. Retention along the generated chain is proved.
4. Read [the exclusion at step two](proof/ThermalThree.lean#L251) and [production at step three](proof/ArrowPaired.lean#L331). The [joint stage statement](proof/TraceStages.lean#L94) distinguishes having a pair of skew-adjoint reciprocal multipliers from returning the blank.
5. Read [the full trace theorem](proof/ThermalReconstruction.lean#L298). The history restricts the possible output. The original pair of input positions remains available. This distinction also matters for the second-stage record in Appendix A.

## Checking the supplement

Unzip the archive and work inside `DRK-Lean/`. With Python 3.10 or later, the following commands use only the standard library. They check the manifest, inspect saved declarations and show one path through statement and proof dependencies.

```sh
python3 -B check.py --review
python3 -B check.py --show shell_orbit
python3 -B check.py --show ContactInput.observe
python3 -B check.py --why trace_stages_from_datum thermal_second_no_blank
```

For a **fresh kernel replay** use the official Lean 4.29.1 release on a 64-bit POSIX system with Python, `fcntl.flock` and `/bin/ps` reporting RSS in KiB. With Elan, install the release once if needed.

```sh
elan toolchain install leanprover/lean4:v4.29.1
python3 -B check.py --replay
```

The checker looks in `$ELAN_HOME/toolchains/leanprover--lean4---v4.29.1/bin/lean` (default Elan home `~/.elan`). For a direct installation set `DRK_LEAN` to the absolute path of that distribution's `bin/lean`. The loader checks the release and compiler commit before reading proof terms. The archive uses Lean's native module data format. Run with a compatible build of that release.

The replay uses a temporary directory, a private Lean search path and one compiler process at a time. The guard sets one worker, a 7,500 MiB allocation limit and an RSS monitor. It waits for the shared lock and stops on a competing unguarded Lean or Lake process or an unavailable monitor. Closing background Lean servers may be necessary. The checker runs locally without Lake, Mathlib, a repository checkout or network access. It leaves the source tree unchanged. A successful run ends with `Fresh replay and complete dependency comparison passed.`

## Theorem index

The first five rows correspond to the table in Appendix C.2. The final three correspond to Appendix C.3. Each example constructs an instance and depends on its general result.

| Article | General theorem | Closed example |
| --- | --- | --- |
| §§8–9, order and replacement | [thermal_feedback_from_datum](proof/ThermalFeedbackComparison.lean#L91) | [thermal_feedback_witness](proof/ThermalFeedbackComparison.lean#L177) |
| §10, recovery from the full record | [thermal_rebuild_from_datum](proof/ThermalReconstruction.lean#L298) | [thermal_rebuild_witness](proof/ThermalReconstruction.lean#L399) |
| §§6–7, recovery and one-cell ambiguity | [sight_return](proof/SightReturn.lean#L86) | [sight_model](proof/SightReturn.lean#L111) |
| §§7–10, simultaneous results for the same tables | [thermal_sight_from_datum](proof/ThermalObservability.lean#L22) | [thermal_sight_witness](proof/ThermalObservability.lean#L136) |
| Theorem 8.4, first occurrences | [thermal_three_from_datum](proof/ThermalThree.lean#L280) | [thermal_three_witness](proof/ThermalThree.lean#L376) |
| Appendix A, first-step obstruction | [thermal_trace_one_from_datum](proof/TraceOne.lean#L284) | [thermal_trace_one_witness](proof/TraceOne.lean#L303) |
| Appendix A, blank test | [thermal_trace_blank_from_datum](proof/TraceBlank.lean#L232) | [thermal_trace_blank_witness](proof/TraceBlank.lean#L250) |
| §8 and Appendix A, adjoints and restricted records | [trace_stages_from_datum](proof/TraceStages.lean#L131) | [trace_stages_witness](proof/TraceStages.lean#L172) |

## Scope of the formal claims

- **Selection.** The observation and the two cubic graphs are equivalent at the given unit. The formal input has no chosen field, measurement values, frame, stage count, kernel or exponent. The test of the two indices is relative to the stated observation. It asks a different question from changing the observation and comparing output records.
- **Recovery.** The package proves recovery through the blank, the one-step obstruction, the existence of a [pair-only output](proof/TraceLabel.lean#L244) at step two and its [possible sources](proof/TraceCross.lean#L71). It proves the [restricted-input obstruction](proof/TraceStages.lean#L27). The reconstruction of contact from one qualifying output in equations (A.6)–(A.11) is a proof in the article.
- **Uniqueness.** The archived orbit theorem and [matched sphere theorem](proof/ArrowPaired.lean#L93) supply the relational facts used in Appendix B. The independent comparison of arbitrary powers and scales in Theorem B.2, the test in Proposition B.4 and the examples of different choices of witnesses are mathematical arguments in the article.
- **Coordinates and analysis.** The full ordered-field characterization and converse, the coordinate arguments and the analytic reproducing identities in §11 remain outside this formal verification.

## What is checked

| Dependency set | General statements | Including their examples |
| --- | ---: | ---: |
| First five pairs | 3,578 | 6,817 |
| All eight pairs | 3,624 | 6,865 |

Each number counts the union of dependencies, including references in both types and proof terms. It excludes extra recursors generated by the kernel. The selection closure contains 3,266 declarations. The examples use a constructed field and natural number arithmetic. These suppliers are absent from the general arguments.

The 23 files in [proof](proof/) elaborate 338 declarations, including the three in `Selection.lean`. The remaining 6,527 declarations are supplied as serialized kernel terms in `support/terms.gz`. Those terms contain the earlier proofs, including the construction used by the examples. Their original tactic scripts are not part of this distribution. The [loader](audit/Basis.lean) makes the terms available during elaboration. The [auditor](audit/Replay.lean) checks that the paper's results use every declaration in the archive and in the proof files. Historical namespace components are retained to preserve the identities of the declarations.

The auditor compares the binders and input type of every general result with `polar_select`. It collects the required terms, rejects axiom declarations, placeholders, unsafe or partial declarations and quotient primitives, and resubmits each of the four collections to an empty kernel environment at trust level zero. It tests rejection of a damaged copy of each general proof and the selection proof. The checker compares the fresh dependency graph with the saved inventory. Lean's kernel and type theory remain part of the verification.

## Files and provenance

- `PAPER.sha256` identifies the companion PDF and the exact LaTeX source by SHA-256. Neither file is needed for replay. `SHA256SUMS` covers the supplement files apart from itself.
- `support/suppliers.json.gz` records the 6,527 archived declarations and the three selection declarations. `support/entries.json.gz` records the subsequent 335 declarations, comprising 291 in the first five pairs and 44 more for the restricted records. The saved displays support inspection. Some older definition displays abbreviate subterms with an ellipsis. Replay uses the full terms.
- [check.py](check.py) is the entry point. [audit/lean_guard.py](audit/lean_guard.py) supervises the compiler. The two Lean files in `audit/` use Lean's compiler API for verification. The mathematical source files import only the local proof modules and the adapter to the bundled terms.
