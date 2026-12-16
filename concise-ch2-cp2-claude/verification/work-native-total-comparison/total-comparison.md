# What a successful return forces

The input to the unmarked test is a type X and a relation K(x,y,z). A cell records whether the comparison of x with y admits label z. All three positions range over X. Agreement means a logical equivalence for each triple. This retains labels that a list of preserving permutations could lose.

## Motions of the two positions

Read incidence from comparisons with an output label that has a constant row, allowing either order of the two inputs. This gives the symmetric relation `Links K`. A radial test on two points asks whether they coincide or have no common incident neighbour. `Aligned` allows the second point to have the same incidence row as a radial representative.

A [linked pair](NativeTotalPairs.lean) consists of two correspondences M and N. Each covers both its source and target and preserves membership in every line through the centre as detected by alignment. If M takes x to u and N takes y to v, every label z must satisfy both

```text
K(x,y,z) ↔ K(u,v,z)
K(y,x,z) ↔ K(v,u,z).
```

The other position supplies a witness against which to compare whole rows. This gives the pencil parallelism law in `LinkedPair.parallel`. Reversing, composing and transporting pairs by a simultaneous symmetry are [proved operations](NativeTotalTransfer.lean). The correspondences may be multivalued. On a successful table the orbit of a live point together with the origin is its entire line, by `total_orbit`.

A constant row o with label e suggests zero and one. On their scalar line the [product](NativeTotalProduct.lean) of x and y is the image of y under a first correspondence taking e to x, with a separate zero case. To read a pairing of x with y, compare the incidence of x with the moved y against that of a candidate scalar with the moved e for every such movement. If the opposite correspondence takes e to b, pairing e with b reads the [reciprocal](NativeTotalInverse.lean) of x. The pairing step matters. Theorems `total_inverse_domain` and `total_inverse_value` prove the exact nonzero scalar domain and uniqueness on both sides under the recovered datum.

## Which trials count

[Trial](NativeTotalBasis.lean) imposes simultaneous constraints on candidate marks e, f and o.

* The row o is constant with label e, and o is an incidence origin.
* On the line of e, every aligned point is o or an image of e under a linked pair. Any two such images are radial to one another.
* Every point admits a simultaneous label motion into that line.
* A simultaneous label motion exchanges e and f. At each live point whose incidence row it fixes, it also fixes the rows of all its partners.

The construction still uses projective notions such as slides, point shifts and the scan. Its [joint reading](NativeTotalCompare.lean) asks that both participants admit a pairing with e. It follows the shifted comparison and the shifted unit diagonal together through a [paired path](NativeTotalTrack.lean), with a [completed projection scan](NativeTotalTrip.lean). The [substitution rule](NativeTotalOrbit.lean) allows chains of variations of each participant. A trial is productive if even one joint reading exists. It succeeds if the reading with substitutions agrees with K at every cell.

This makes an earlier universal column condition derivable. Success makes the substitutions preserve K and hence the incidence rows. Equal rows preserve the literal joint reading, so the substitutions can be removed. For any x, the cell K(o,x,e) now gives a reading involving x. That supplies the required address for x. The unit orbit gives column calibration. The stable exchange and the possible orientations give exchange and movement along other lines.

The proof of [ReturnsAt.spine](NativeTotalSite.lean#L91) combines these consequences with the completed scan. Its separation result for equal rows is double negation of point equality. [ReturnsAt.expand](NativeTotalForward.lean#L50) keeps the stopping test fixed while deriving expansion. This supplies the anchor needed to compare the two projection procedures. The [two directions](NativeTotalReverse.lean#L35) then give

```text
ReturnsAt K e f o  ↔  Datum K e f o
WholeComparison K  ↔  ∃ e f o, ReturnsAt K e f o
WholeComparison K  ↔  Reflects K.
```

The unmarked rule compares intersection and containment against arbitrary test relations across all productive replies. One return forces every productive trial to succeed with the same o and e. The transverse mark f may vary. Every reply admits another reply and all second replies agree with K. A predicate of tables that respects entrywise agreement holds on K exactly when it holds on all replies. This is the scope of [WholeComparison.propositions](NativeTotalReverse.lean#L72).

## Projection yields two measurements

Take any pair x and y. The shifted entry is the pairing moved by a slide taking o to e. To project u from x to y, find v such that the shifted x,y entry acting on u and the shifted y,y entry acting on v have the same endpoint. Project e forward and the result back with x and y exchanged. Call the return s. Find a radial q for which the point shift combining s with q reaches e.

The [unmarked graphs](NativeTotalValues.lean#L35) quantify over the marks. The proof identifies them with the [compact measurements](../work-native-pencil-measure/NativePencilMeasure.lean). Here s is the project's complementary spread, the normalized squared overlap. The residual q is quadrance. This convention concerns a pair of points. A three-point angular spread and the domain of a noncompact extension require separate analysis.

[WholeComparison.arithmetic](NativeTotalArithmetic.lean#L56) gives both readings for every pair, with uniqueness, and proves **s + q = 1** using the recovered addition. Supply either full ternary graph of readings on X. The decoder determines incidence, reconstructs a comparison table agreeing with K, and recovers the same unmarked test. Its [arithmetic constructions](../work-native-pencil-measure/NativePencilAxis.lean) use shifts for addition and subtraction, scaling for multiplication and iteration for powers at exponent marks generated by unit steps. Multiplicative idempotents give the two truth values. Product and sum less product give conjunction and disjunction. The [laws](../work-native-pencil-measure/NativePencilUnits.lean) accompany the graphs. In particular, `orbit_multiply` and `orbit_reciprocal` identify the drawn operations with the direct paired readings.

The two routes admit a check on uniqueness. If two successful tables on X share one complete measurement graph, reconstructing from that graph proves entrywise agreement. A single value for one pair does not suffice for this argument.

## Limits of the bootstrap

The input procedure and the value definitions can be inspected independently of the proofs identifying their outputs. The [dependency checker](check_boundary.py) tests 13 definitions for trials and comparison, five for symmetries and scalar readings, nine for paths and projections and six for output. The input avoids prior multiplication, addition, the datum, calibrated scale, dilation and the previous reading rules. The five symmetry definitions also avoid slides, shifts, grids and scans. Proofs identifying the outputs reuse the previously established geometric arithmetic. These are dependencies on proved results, with each hypothesis retained.

[TotalSupport](NativeTotalSupport.lean) additionally requires a successful trial realizing the given incidence, a common nonidentity symmetry fixing e and f, coverage, intersection for every source and uniqueness at one source. One symmetry for either measurement suffices for the common symmetry. The [supported solution with sweep](NativeTotalBook.lean) at some orientation is equivalent to these combined requirements at some origin. A fixed orientation retains a phase condition.

The open selection problem is to force the trial and return procedure from the primitive datum and construct its full complex geometry. Exact preservation by itself has yet to supply these hypotheses. The kernel replays check each proof relative to Lean's formation and inference rules. Proving stability of table predicates leaves those rules external.
