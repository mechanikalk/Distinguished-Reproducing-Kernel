# The Reproduction of Geometry and Its Unit

**Lean supplement 1.3** · Karl J. Kreder III · *From Incidence to a Reproducing Kernel and Back*

This supplement accompanies the revised 34-page article. It contains the general proofs, a separate construction of an example and the code to replay their proof terms in an empty Lean kernel. The [theorem index](#theorem-index) and [scope notes](#scope-of-the-formal-claims) identify the results covered.

## Verification

Unpack the ZIP and work inside `DRK-Lean-1.3/`. To check the file hashes and local imports without starting Lean, run `python3 -B check.py --review`.

For the complete verification, install the official Lean 4.29.1 release if needed and run the checker. With Elan, the commands are

```sh
elan toolchain install leanprover/lean4:v4.29.1
python3 -B check.py --replay
```

To verify the general theorems on their own, run `python3 -B check.py --general`. The full command includes this check. Both commands build in a new temporary directory and end with `Fresh replay and complete dependency comparison passed.` on success.

The checker needs Python 3.10 or newer on a 64-bit POSIX system with `fcntl.flock` and `/bin/ps` reporting RSS in KiB. It uses the standard Elan installation under `$ELAN_HOME` or `~/.elan`. For a direct installation, set `DRK_LEAN` to the absolute path to that release's `bin/lean`. Once Lean is installed there is no network access or dependency download. The checker runs without Lake, Mathlib, Git, cached compilation products or previously saved proof terms.

The compiler runs one process at a time with one worker and an allocation and RSS limit of 7,500 MiB. The checker waits for the shared lock. It stops if it detects an unrelated Lean or Lake process or cannot read the monitor. Background Lean editors may need to be closed.

To inspect a source declaration without compiling anything, use its name as written in the file. To trace a dependency, use `--why` with a replay. For example,

```sh
python3 -B check.py --show polar_select polar_closed
python3 -B check.py --show ActiveLink SameViews ReadThrough
python3 -B check.py --show LabelDecoder LabelPlus LabelTurn
python3 -B check.py --general --why record_return_from_datum label_centre
python3 -B check.py --replay --why record_return_witness pencil_exists
```

## A short reading route

1. Read [the input and observation](DEFINITIONS.md). The data are a type of positions, a relation, an occupied entry and the two laws of §2. The input stops before the conclusion `(∃ e, Q e e) ∧ …` in [polar_select](proof/Selection.lean#L29).
2. Look at the two equivalences in that theorem. At a fixed unit they test both graphs together. The observation of §7 fixes their ordering. [polar_recover](proof/Selection.lean#L17) gives the return to the three input clauses. [polar_closed](existence/Existence.lean#L18) supplies an instance.
3. Compare [the matches](proof/ArrowMeasurements.lean#L296) with [the replacement](proof/ArrowPaired.lean#L297). Matching uses every equal diagonal in the open ball. A replacement contains only outputs. Retention along the generated chain is proved.
4. Read [the exclusion at step two](proof/ThermalThree.lean#L251) and [production at step three](proof/ArrowPaired.lean#L331). The [joint stage statement](proof/TraceStages.lean#L94) distinguishes having a pair of skew-adjoint reciprocal multipliers from returning the blank.
5. Read [the full trace theorem](proof/ThermalReconstruction.lean#L298). The history restricts the possible output. The original pair of input positions remains available. This distinction also matters for the second-stage record in Theorem 11.1.
6. For the recovery at step two, read [LabelDecoder](proof/LabelDecoder.lean#L22). Its only data are one binary relation and the two positions under test. [RecordComparison](proof/RecordLaw.lean#L76) states the four equivalent conditions of Theorem 11.3. The joint proof starts at [record_return_from_datum](proof/RecordReturn.lean#L101).

## How the sources fit together

- **General argument.** [Selection](proof/Selection.lean) imports [Foundation](proof/Foundation.lean) and its supporting chapters. The contact relation, operations, geometry and two ordered tables are studied on the same positions. [RecordReturn](proof/RecordReturn.lean) brings together the general proofs. The headings inside the earlier chapters identify the source units from which the declarations were drawn.
- **Existence.** [ModelRationals](existence/ModelRationals.lean), [ModelTower](existence/ModelTower.lean), [ModelOrder](existence/ModelOrder.lean) and [ModelArithmetic](existence/ModelArithmetic.lean) construct the scalar example and its plane. [Model](existence/Model.lean) finishes the example with `pencil_exists`. [Existence](existence/Existence.lean) proves `polar_closed` and applies each of the nine general theorems to an actual instance. No file in [proof](proof/) imports this branch.
- **Tools.** [Two proof-producing tactics](tactics/) handle identities in the example. They use Lean's elaborator API. The [auditor](audit/AuditCore.lean) rejects a proof that depends on their implementations. It reconstructs the declarations used by the proofs directly from the fresh build.

## Theorem index

For **Corollary 9.2** on the reproduced unit, [thermal_pair_unit](proof/ArrowPaired.lean#L313) gives every name of the unit for every nonempty input. The [blank singleton calculation](proof/ThermalReconstruction.lean#L45) forces any common output to be in that same row. This gives uniqueness on distinct rows.

All nine general results start with the same input as selection. Each example constructs an instance and depends on its general result.

| Article | General theorem | Closed example |
| --- | --- | --- |
| §§9–10, order and replacement | [thermal_feedback_from_datum](proof/ThermalFeedbackComparison.lean#L91) | [thermal_feedback_witness](existence/Existence.lean#L41) |
| Theorem 10.3, recovery from the full record | [thermal_rebuild_from_datum](proof/ThermalReconstruction.lean#L298) | [thermal_rebuild_witness](existence/Existence.lean#L57) |
| §§7–8, recovery and one-cell ambiguity | [sight_return](proof/SightReturn.lean#L86) | [sight_model](existence/Existence.lean#L71) |
| §§8–10, simultaneous results for the same tables | [thermal_sight_from_datum](proof/ThermalObservability.lean#L22) | [thermal_sight_witness](existence/Existence.lean#L81) |
| Theorem 9.5, first occurrences | [thermal_three_from_datum](proof/ThermalThree.lean#L280) | [thermal_three_witness](existence/Existence.lean#L105) |
| Theorem 11.1, first-step obstruction | [thermal_trace_one_from_datum](proof/TraceOne.lean#L284) | [thermal_trace_one_witness](existence/Existence.lean#L118) |
| Equation (11.5), blank test | [thermal_trace_blank_from_datum](proof/TraceBlank.lean#L232) | [thermal_trace_blank_witness](existence/Existence.lean#L126) |
| §§9 and 11, adjoints and restricted records | [trace_stages_from_datum](proof/TraceStages.lean#L131) | [trace_stages_witness](existence/Existence.lean#L134) |
| Theorems 11.1 and 11.3, Propositions 11.5 and 11.6 | [record_return_from_datum](proof/RecordReturn.lean#L101) | [record_return_witness](existence/Existence.lean#L142) |

Theorem 11.1 uses all original input pairs. Only the outputs are restricted to the chosen stage. Two replacements suffice for recovery. The blank first occurs as an output at the third replacement (Theorem 9.5).

## Recovering contact from a single output

For any retained output that appears over a pair and never over a singleton, let B(z,x) mean that the output occurs at (z,x). Only the original positions and this one binary relation are used by the decoder. The positions remain available as inputs even when the output filter contains just the second stage.

1. The allowed pairing values form a nonempty set W. They are the two possible orders of the shifted cubic. One occurrence supplies a root. [LabelRoots](proof/LabelRoots.lean) covers W by at most six rows, with repetitions allowed. Zero is excluded by the absence of singleton hits.
2. [LabelAxis](proof/LabelAxis.lean) reconstructs each line by double disjointness and proves the fibre formula. [LabelStabilizer](proof/LabelStabilizer.lean) rules out a nonidentity dilation preserving W. [LabelAgreement](proof/LabelAgreement.lean) then recovers the original directional agreements and equality of rows.
3. [LabelOperations](proof/LabelOperations.lean) reconstructs addition by testing all total sum relations compatible with the blank and the directional agreements. It characterizes the relations preserving those agreements, fixing blanks and returning to the original row after three steps. These are precisely scalar actions by cube roots of unity in the sense of the two implications in `label_operations`.
4. To test Q(y,x), require x to be live. Translate the column at x by y, apply each such turn, and translate back. Test whether every original incidence survives. For a = h(y,x), the test says that a + W is invariant under multiplication by cube roots of unity. The shifted cubic already gives this invariance for 1 + W. [LabelCentre](proof/LabelCentre.lean) compares a turn about one centre with its inverse about the other. Their composite translates W into itself. [LabelShift](proof/LabelShift.lean) rules out a nonzero translation using the internal counts. A nonidentity turn therefore forces a = 1. The converse follows by cubing the multiplier.
5. [RecordReturn](proof/RecordReturn.lean) applies this decoder to the very same binary relation for both presentations. The common singleton outputs give the unit row. The prescribed observation fixes the order of the two graphs.

## Scope of the formal claims

- **Selection.** The observation and the two cubic graphs are equivalent at the given unit. The formal input has no chosen field, measurement values, frame, stage count, kernel or exponent. The test of the two indices is relative to the stated observation. It asks a different question from changing the observation and comparing output records.
- **Recovery.** The package proves the one-step obstruction, the exact blank threshold and recovery from every label occurring on a pair alone. For Theorem 11.1 the rotation test above handles the sets of values produced by the two cubic readings. The general finite-level Lemma 11.2 and the summation identities (11.9) and (11.11) are proved in the article.
- **Uniqueness.** Theorem 11.3 compares the selected solutions with the observation and replacement rule fixed. Its four tests are equivalent on the original positions, including repeated names. [MatchOrbit](proof/MatchOrbit.lean) proves Proposition 11.5 with the full partner action on the witness. [MatchTest](proof/MatchTest.lean) proves Proposition 11.6. [MatchDeletion](proof/MatchDeletion.lean) treats the normalized deletion and more generally the removal of at most one nonzero witness row per source. Theorem 11.4 concerns a larger family of competing powers and scales. Its proof and the example preserving stages while changing singleton incidences remain in the article.
- **Coordinates and analysis.** The full ordered-field characterization and converse in Theorem 6.1, the coordinate arguments including the inverse differential in §7.4, and the analytic reproducing identities in §12 remain outside this formal verification.

## What the empty-kernel check establishes

The general import tree is compiled first. [GeneralReplay](audit/GeneralReplay.lean) checks that the example field and `polar_closed` are absent and compares all nine input types and binders with `polar_select`. The complete run then builds the existence branch and checks the ten closed statements with [Replay](audit/Replay.lean). Each witness must refer directly to the corresponding general result, `polar_closed` and `polar_recover`.

For each of the three groups below, the checker collects all dependencies in both statements and proofs, including their inductive families. Each column is checked separately in a new Lean kernel environment with zero imports, zero initial constants and trust level zero. Counts exclude recursors added by the kernel beyond those requested.

| Results in theorem-index order | General | With the examples |
| --- | ---: | ---: |
| First five | 3,436 | 6,630 |
| First eight | 3,482 | 6,678 |
| All nine | 3,532 | 6,729 |

The checks reject axiom declarations, placeholders, quotient primitives, unsafe and partial declarations. They compare the reconstructed kernel entries with those collected and test rejection of deliberately damaged general and existence proofs. The checker verifies release fingerprints of the fresh dependency graphs and checks that adding the example preserves the general graph.

Lean supplies its type theory, implicit prelude and compiler. The replay includes the used prelude declarations. The general proofs have no dependency on the constructed field or native natural-number arithmetic. The example uses both. Empty-kernel replay still relies on Lean's kernel.

`PAPER.sha256` identifies the companion PDF and its LaTeX source. Neither is needed to run the checker. `SHA256SUMS` lists the exact contents of this supplement apart from the manifest itself.

## Edition note

Version 1.3 updates the article references, guide and checksums. All Lean files, verification scripts and the toolchain specification are byte-for-byte identical to version 1.2. Two comments retain the former numbering. [Theorem 8.4](proof/ThermalThree.lean#L277) is now Theorem 9.5, and [Theorem B.1](proof/RecordLaw.lean#L74) is now Theorem 11.3.
