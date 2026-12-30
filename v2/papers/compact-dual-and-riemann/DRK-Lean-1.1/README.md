# The Distinguished Reproducing Kernel

**Independent Lean verification 1.1** · Karl J. Kreder III · *Exact return under repeated evaluation*

This optional archive covers the relational results indicated below in the 34-page article. It contains the selection theorem, nine general results, their closed examples and the declarations those proofs use. The article stands on its mathematical proofs. Everything required for replay apart from Python, the indicated Lean distribution and standard system utilities is here.

## A short reading route

1. Read [the input and observation](DEFINITIONS.md). The data are a type of positions, a relation, an occupied entry and the two laws of §2. The input stops before the conclusion `(∃ e, Q e e) ∧ …` in [polar_select](proof/Selection.lean#L29).
2. Look at the two equivalences in that theorem. At a fixed unit they test both graphs together. The observation of §6 fixes their ordering. [polar_recover](proof/Selection.lean#L17) gives the return to the three input clauses. [polar_closed](proof/Selection.lean#L78) supplies an instance.
3. Compare [the matches](proof/ArrowMeasurements.lean#L296) with [the replacement](proof/ArrowPaired.lean#L297). Matching uses every equal diagonal in the open ball. A replacement contains only outputs. Retention along the generated chain is proved.
4. Read [the exclusion at step two](proof/ThermalThree.lean#L251) and [production at step three](proof/ArrowPaired.lean#L331). The [joint stage statement](proof/TraceStages.lean#L94) distinguishes having a pair of skew-adjoint reciprocal multipliers from returning the blank.
5. Read [the full trace theorem](proof/ThermalReconstruction.lean#L298). The history restricts the possible output. The original pair of input positions remains available. This distinction also matters for the second-stage record in Appendix A.
6. For the recovery at step two, read [LabelDecoder](proof/LabelDecoder.lean#L22). Its only data are one binary relation and the two positions under test. [RecordComparison](proof/RecordLaw.lean#L76) states the four equivalent conditions of Theorem B.1. The joint proof starts at [record_return_from_datum](proof/RecordReturn.lean#L101).

## Checking the supplement

Unzip the archive and work inside `DRK-Lean/`. With Python 3.10 or later, the following commands use only the standard library. They check the manifest, inspect saved declarations and show one path through statement and proof dependencies.

```sh
python3 -B check.py --review
python3 -B check.py --show shell_orbit
python3 -B check.py --show ContactInput.observe
python3 -B check.py --why trace_stages_from_datum thermal_second_no_blank
python3 -B check.py --show LabelDecoder LabelPlus LabelTurn
python3 -B check.py --why record_return_from_datum label_centre
```

For a **fresh kernel replay** use the official Lean 4.29.1 release on a 64-bit POSIX system with Python, `fcntl.flock` and `/bin/ps` reporting RSS in KiB. With Elan, install the release once if needed.

```sh
elan toolchain install leanprover/lean4:v4.29.1
python3 -B check.py --replay
```

The checker looks in `$ELAN_HOME/toolchains/leanprover--lean4---v4.29.1/bin/lean` (default Elan home `~/.elan`). For a direct installation set `DRK_LEAN` to the absolute path of that distribution's `bin/lean`. The loader checks the release and compiler commit before reading proof terms. The archive uses Lean's native module data format. Run with a compatible build of that release.

The replay uses a temporary directory, a private Lean search path and one compiler process at a time. The guard sets one worker, a 7,500 MiB allocation limit and an RSS monitor. It waits for the shared lock and stops on a competing unguarded Lean or Lake process or an unavailable monitor. Closing background Lean servers may be necessary. The checker runs locally without Lake, Mathlib, a repository checkout or network access. It leaves the source tree unchanged. A successful run ends with `Fresh replay and complete dependency comparison passed.`

## Theorem index

All nine general results start with the same input as selection. Each example constructs an instance and depends on its general result.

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
| Appendices A and B, one-output recovery, record uniqueness and the matches | [record_return_from_datum](proof/RecordReturn.lean#L101) | [record_return_witness](proof/RecordReturn.lean#L131) |

## Recovering contact from a single output

For any retained output that appears over a pair and never over a singleton, let B(z,x) mean that the output occurs at (z,x). Only the original positions and this one binary relation are used by the decoder. The positions remain available as inputs even when the output filter contains just the second stage.

1. The allowed pairing values form a nonempty set W. They are the two possible orders of the shifted cubic. One occurrence supplies a root. [LabelRoots](proof/LabelRoots.lean) covers W by at most six rows, with repetitions allowed. Zero is excluded by the absence of singleton hits.
2. [LabelAxis](proof/LabelAxis.lean) reconstructs each line by double disjointness and proves the fibre formula. [LabelStabilizer](proof/LabelStabilizer.lean) rules out a nonidentity dilation preserving W. [LabelAgreement](proof/LabelAgreement.lean) then recovers the original directional agreements and equality of rows.
3. [LabelOperations](proof/LabelOperations.lean) reconstructs addition by testing all total sum relations compatible with the blank and the directional agreements. It characterizes the relations preserving those agreements, fixing blanks and returning to the original row after three steps. These are precisely scalar actions by cube roots of unity in the sense of the two implications in `label_operations`.
4. To test Q(y,x), require x to be live. Translate the column at x by y, apply each such turn, and translate back. Test whether every original incidence survives. For a = h(y,x), the test says that a + W is invariant under multiplication by cube roots of unity. The shifted cubic already gives this invariance for 1 + W. [LabelCentre](proof/LabelCentre.lean) compares a turn about one centre with its inverse about the other. Their composite translates W into itself. [LabelShift](proof/LabelShift.lean) rules out a nonzero translation using the internal counts. A nonidentity turn therefore forces a = 1. The converse follows by cubing the multiplier.
5. [RecordReturn](proof/RecordReturn.lean) applies this decoder to the very same binary relation for both presentations. The common singleton outputs give the unit row. The prescribed observation fixes the order of the two graphs.

## Scope of the formal claims

- **Selection.** The observation and the two cubic graphs are equivalent at the given unit. The formal input has no chosen field, measurement values, frame, stage count, kernel or exponent. The test of the two indices is relative to the stated observation. It asks a different question from changing the observation and comparing output records.
- **Recovery.** The package proves the one-step obstruction, the exact blank threshold and recovery from every label occurring on a pair alone. It uses the rotation test above to prove the conclusion of Appendix A. The explicit counting and summation identities (A.7) and (A.11) remain proofs in the article.
- **Uniqueness.** The four tests in Theorem B.1 are equivalent for the selected solutions. [MatchOrbit](proof/MatchOrbit.lean) proves Proposition B.3 with the full partner action on the witness. [MatchTest](proof/MatchTest.lean) proves Proposition B.4. [MatchDeletion](proof/MatchDeletion.lean) treats the normalized deletion and more generally the removal of at most one nonzero witness row per source. Theorem B.2 concerns a larger family of competing powers and scales. Its proof and the example preserving stages while changing singleton incidences remain in the article.
- **Coordinates and analysis.** The full ordered-field characterization and converse, the coordinate arguments and the analytic reproducing identities in §11 remain outside this formal verification.

## What is checked

| Dependency set | General statements | Including their examples |
| --- | ---: | ---: |
| First five pairs | 3,578 | 6,817 |
| First eight pairs | 3,624 | 6,865 |
| All nine pairs | 3,674 | 6,916 |

Each number counts the union of dependencies, including references in both types and proof terms. It excludes extra recursors generated by the kernel. The selection closure contains 3,266 declarations. The examples use a constructed field and natural number arithmetic. These suppliers are absent from the general arguments.

The 39 files in [proof](proof/) elaborate 389 declarations, including the three in `Selection.lean`. The remaining 6,527 declarations are supplied as serialized kernel terms in `support/terms.gz`. Those terms contain the earlier proofs, including the construction used by the examples. Their original tactic scripts are not part of this distribution. The [loader](audit/Basis.lean) makes the terms available during elaboration. The [auditor](audit/Replay.lean) checks that the paper's results use every declaration in the archive and in the proof files. Historical namespace components are retained to preserve the identities of the declarations.

The auditor compares the binders and input type of every general result with `polar_select`. It collects the required terms, rejects axiom declarations, placeholders, unsafe or partial declarations and quotient primitives, and resubmits each of the six collections to an empty kernel environment at trust level zero. It tests rejection of a damaged copy of each general proof and the selection proof. The checker compares the fresh dependency graph with the saved inventory. Lean's kernel and type theory remain part of the verification.

## Files and provenance

- `PAPER.sha256` identifies the companion PDF and the exact LaTeX source by SHA-256. Neither file is needed for replay. `SHA256SUMS` covers the supplement files apart from itself.
- `support/suppliers.json.gz` records the 6,527 archived declarations and the three selection declarations. `support/entries.json.gz` records the subsequent 386 declarations, comprising 291 in the first five pairs, 44 more for restricted records and 51 for comparison and single-output recovery. The saved displays support inspection. Some older definition displays abbreviate subterms with an ellipsis. Replay uses the full terms.
- [check.py](check.py) is the entry point. [audit/lean_guard.py](audit/lean_guard.py) supervises the compiler. The two Lean files in `audit/` use Lean's compiler API for verification. The mathematical source files import only the local proof modules and the adapter to the bundled terms.
