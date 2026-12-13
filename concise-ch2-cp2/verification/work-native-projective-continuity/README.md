# Continuity from projective contact

This [separate Lean development](NativeContinuityDual.lean) extends the
[symmetry and arithmetic results](../work-native-symmetry-generation/README.md).
See the [proof guide and open assumptions](contact-and-continuity.md).

The central result is [probe_iff](NativeContinuityStable.lean).
For a mobile plane with two contacting generators, preservation of one
contact by the possible outputs of a constant observation is equivalent
to stability of incidence, conjugation, inversion, addition, subtraction
and multiplication under all the specified observations. The theorem
does not require a prior continuity law or the existence of an output
for every observation.

| Question | Lean entry |
| --- | --- |
| What is the size test? | [Bounds](NativeContinuityBounds.lean), [parallelogram identity](NativeContinuitySum.lean), [balls](NativeContinuityBall.lean) |
| How can the mirror give a turning? | [skew_quotient](NativeContinuitySkew.lean), [generator_iff](NativeContinuitySource.lean) |
| Does the orientation matter for streams? | [printed_iff and run_iff](NativeContinuityOrient.lean) |
| How are products controlled? | [finite expression bounds](NativeContinuityExpr.lean), [local product estimate](NativeContinuityProduct.lean) |
| Which limits have to exist? | [limit_iff and limits_unique](NativeContinuitySlice.lean), [graph_iff](NativeContinuityGraph.lean) |
| How can the geometry test a candidate output? | [intersection_iff](NativeContinuityIntersection.lean) |
| Where do the rows determine a single point? | [settled_point](NativeContinuityRows.lean) |
| Where are contact and arithmetic linked? | [intersection_contact](NativeContinuityContact.lean), [separated_of_contact](NativeContinuityProbe.lean), [stable_iff](NativeContinuityStable.lean) |
| How is the full table checked? | [feedback_iff](NativeContinuityFeedback.lean), [reproduction_test](NativeContinuityReturnTable.lean), [reproducing_iff](NativeContinuityReturn.lean) |
| What returns to solution membership? | [report](NativeContinuityReport.lean), [supported_continuity](NativeContinuitySolution.lean), [Reproducing.solution](NativeContinuityDual.lean) |

## Verification

Use the pinned Lean 4.29.1 compiler and the earlier compiled copies.
Run in this directory.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py --rebuild
```

[Theorem inventory](theorems.json) covers 186 explicitly named theorems
across 35 modules. The [ownership audit](core-owners.json) includes all
246 declarations, including generated theorems. All have empty axiom
lists. The native entry point has no Mathlib or Drk import.

| Empty kernel replay | Roots | Submitted | Additional recursors |
| --- | ---: | ---: | ---: |
| Geometric tests | 5 | 39 | 8 |
| Observation and row tests | 5 | 57 | 8 |
| Complete table criterion | 1 | 130 | 15 |
| Contact and continuity proofs | 3 | 1,074 | 30 |
| Further definitions | 13 | 88 | 10 |
| Public proofs independent of Lean natural numbers | 172 | 1,603 | 47 |
| All public proofs | 183 | 5,206 | 129 |

The seven [replays](kernel-replay.json) overlap. Each starts at trust
level zero with no declarations and no imports. All three private
proofs occur in the public proof closure. The [boundary test](check_boundary.py)
checks exact roots, transitive dependencies, required proof paths and
exclusions. Of 172 public proofs free of `Nat`, 154 also avoid the former
coverage and completion criteria. The remaining 11 of the 183 public
proofs connect to the numbered solution and its reports.

The [scope record](foundation-progress.json) separates these results
from the open problem of deriving every input from the primitive datum.
