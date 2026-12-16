# Two projective measurements from one table of relations

[WholeComparison.paired](NativePairedSigns.lean#L105) proves that either complete compact measurement graph determines the comparison table, arithmetic and both signed pairs of values. The hypothesis is the [whole-table return condition](../work-native-total-comparison/total-comparison.md), equivalent to one successful trial. The six definitions that read values use neither trials nor a scan.

## The drawing

Start with K(x,y,z), the assertion that the ordered pair x,y carries comparison label z. The construction finds an origin o and unit e by looking for a row o whose label is constantly e. On a successful table they are unique.

* Read a pairing using the simultaneous comparison tests for [paired changes of rows and columns](../work-native-total-comparison/NativeTotalProduct.lean). For the positive sign shift the result by e. For the negative sign find the shift from the result to e. This uses [DrawAdd](../work-native-pencil-measure/NativePencilAxis.lean#L29), a test for a point shift on the radial line.
* Read four entries by this rule, at (x,x), (y,y), (x,y) and (y,x). Call the results u, v, a and b in that order. Use the action of the paired changes to obtain d from u and v and c from a and b.
* Require that d is live. Find t whose action takes d to c. A shift combining t and q must reach e. The outputs are q and t.

[PairedBalance](NativePairedBalance.lean#L20) states this test in terms of correspondences. Once the geometric actions have been identified with scalar operations, its equations read

\[
 d=uv,\qquad c=ab,\qquad d\ne 0,\qquad td=c,\qquad t+q=1.
\]

Here q is quadrance. In this project t is the **complementary spread**, the normalized squared overlap on the compact side. This is a two-point quantity. The construction does not supply an independent three-point angle. Keeping the two ordered cross entries lets the proof recover the conjugate factor through the earlier Hermitian law.

## Domain and arithmetic

[Positive values](NativePairedSigns.lean#L29) exist uniquely for all pairs. [Opposite values](NativePairedSigns.lean#L34) exist uniquely precisely when neither point has unit contact. The latter is an incidence test for a nontrivial turn taking the point to an incident point. For either opposite measurement, [the missing diagonal](NativePairedSigns.lean#L50) recovers exactly this excluded locus. This determines where normalization makes sense. Identifying the interior hyperbolic ball still requires a separate argument.

[Agreement with projection](NativePairedSigns.lean#L60) identifies the compact readings with the earlier unit round trip and its residual. A complete graph specifies all triples of one of the two compact readings. From that graph alone [decode_pair](NativePairedSigns.lean#L79) obtains both signed pairs, including the domain restriction. The same graph supplies [TableDrawings](../work-native-pencil-measure/NativePencilUnits.lean#L60), covering addition, subtraction, multiplication, powers at generated exponent marks, unique reciprocals of nonzero scalars and conjunction and disjunction on idempotent scalars. The recovered multiplication and inversion coincide with their direct readings from paired motions.

[The comparison table is unique](NativePairedSigns.lean#L114) among successful tables on the same point type sharing a complete compact measurement graph. This leaves open existence of such a table from weaker hypotheses and uniqueness across different measurements.

## Membership and proof boundaries

[Paired membership](NativePairedBook.lean#L37) carries the additional report at every accepted inherited level while preserving the earlier membership predicate. [Paired witness](NativePairedBook.lean#L45) produces a table and a compact quadrance graph realizing the given geometry under supported membership and sweep. Those hypotheses retain the earlier symmetry and continuity conditions. The [scope record](foundation-progress.json) lists the open problems.

The [raw dependency list](boundary.json) has exactly 38 submitted declarations for the six reading definitions. These include logical constructors, incidence, point shifts and paired motions. They omit the earlier arithmetic, chosen trial, scan, metric, Bool and Nat. All 21 named proofs use earlier proved results and Bool, which indexes the two signs in the previous metric. The 16 geometric proofs avoid Nat and the audited coverage and settling hypotheses. The five membership proofs connect to indexed levels.

The [ownership audit](core-owners.json) reports empty axiom lists for all 33 declarations and no Mathlib or Drk imports. The [kernel replay](KernelReplay.lean) starts with zero declarations, imports and trust level for each of three runs. The 21 [named proofs](theorems.json) together require 10,396 submitted declarations and 230 additional recursors. These checks still rely on Lean's formation and inference rules.

Run the following checks in this separate directory with the pinned toolchain and [preceding checkpoint](../work-native-total-comparison/README.md) available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
