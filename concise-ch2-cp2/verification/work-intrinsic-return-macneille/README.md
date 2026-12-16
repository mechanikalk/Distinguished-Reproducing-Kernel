# Which scalars are available to the two kernels?

[Two planes in one theorem](ReturnMacPair.lean#L51) · [Which outputs generate the scalar line](ReturnMacField.lean#L49) · [Shared comparison states](ReturnMacMatch.lean#L72) · [Inventory](macneille-inventory.md)

## The two solutions

Each example has both the compact and reciprocal tables. Both use the recovered pairing \(h\) and the formulas \(K_+=(1+h)^3\) and \(K_-=\operatorname{inv}_0((1-h)^3)\). The total algebraic table assigns zero at the pole. The open-ball result below restricts the actual inputs.

Let \(S(F)\) denote the iterated closure of an ordered ground field under nonnegative square roots. Both constructions take the complexification by adjoining \(i\), with \(i^2=-1\) and the usual conjugation, and use two coordinates over that field.

| Property | [First plane](ReturnMacFirst.lean#L52) | [Second plane](ReturnMacSecond.lean#L75) |
| --- | --- | --- |
| Self-adjoint line | \(S(\mathbb Q)\) | \(S(\mathbb Q(\sqrt[3]{2}))\) |
| Point domain | \(S(\mathbb Q)[i]^2\) | \(S(\mathbb Q(\sqrt[3]{2}))[i]^2\) |
| Countable and bounded by unit marks on the fixed line | Yes | Yes |
| Contains the doubled unit \(d=1+1\) | Yes | Yes |
| Contains a nonnegative scalar \(r\) with \(r^3=d\) | No | Yes |
| Can output \(d\) on the compact diagonal | No | Yes |
| Can output \(d\) on the reciprocal diagonal inside the open ball | No | Yes |

The [closed theorem](ReturnMacPair.lean#L51) constructs both examples with their previous histories, thermal threshold, unique radial fixed state and failures of simultaneous point representation. The first has a **proper copy** in the second. The copy is a correspondence total on the source and preserves and reflects incidence, both signed tables, the recovered operations, quadrance and spread. Its image contains \(d\). [Every diagonal witness for \(d\)](ReturnMacOutside.lean#L50) in the larger plane is outside this image. Thus the same value can be present throughout the smaller plane's arithmetic without being an output there.

## Exact restrictions on outputs

1. For all inputs on the algebraic plane, [both output sets](ReturnMacRange.lean#L85) are exactly
   \[
        \{x^3:x\text{ is a recovered scalar}\}.
   \]
   Each [unit column](ReturnMacRange.lean#L67) attains this set. The reciprocal kernel reverses the factor by inversion, including the designated zero. The two tables generally give different answers on the same pair.
2. For a self-adjoint target \(d\ge 1\), existence of an output is equivalent to [a compact diagonal reading](ReturnMacBall.lean#L48) and to [a reciprocal diagonal reading strictly inside the unit ball](ReturnMacBall.lean#L68). This uses the existing relation between compact radius and interior radius. These conclusions do not characterize all off-diagonal readings on the restricted ball.
3. [Any additively closed scalar subset](ReturnMacField.lean#L49) containing every output of either full table contains the entire scalar line. In particular, no proper subfield can contain them all. The [proof](ReturnMacSpan.lean#L49) uses the geometric operations to obtain \(t\) with \(6t=x\), then
   \[
     x=(t+1)^3+(t-1)^3+(-t)^3+(-t)^3 .
   \]
   Thus [closure of the output set itself under addition](ReturnMacField.lean#L71) holds exactly when every scalar is a cube. In the first example \(1\) occurs and \(1+1\) does not. No claim is made that adjoining a single cube root makes all scalars cubes.

## A comparison state for a missing value

For a set \(A\) of self-adjoint readings, form its [MacNeille closure](ReturnMacBase.lean#L48)
\[
  C(A)=\{x:x=x^*,\ \forall b,\ (\forall a\in A,\ a\le b)\ \Longrightarrow\ x\le b\},
\]
where \(b\) ranges over self-adjoint scalars. A state here means an inhabited, bounded fixed set of this operation. A state is principal when it consists exactly of the readings below a single self-adjoint point. Two states agree when they have the same members. No equality of predicates is required.

* Every [bounded collection of points](ReturnMacProfile.lean#L90), including the empty one, has exactly one nonnegative state giving all its upper radius comparisons. The proof closes the set of squared radii with zero adjoined. A point gives the same comparisons exactly when the state is principal. A [bounded inhabited family of states](ReturnMacJoin.lean#L49) has a least upper state.
* The [sum](ReturnMacAdd.lean#L54) is obtained by closing the pairwise sums. It is associative, commutative, has zero and agrees with the original addition on principal states. Negation reverses the upper bounds. The [additive inverse law](ReturnMacNeg.lean#L142) uses the bound by unit marks. A strictly negative upper bound on the sum with its negative would allow a fixed positive amount to be subtracted repeatedly from any upper bound of the original state.
* For nonnegative states \(U,V\), the cubic relation tests \(x\in U\) exactly when \(x^3\in V\), for every nonnegative scalar \(x\). [Each \(V\) has a unique root state](ReturnMacRoot.lean#L62). [That state is principal](ReturnMacReal.lean#L63) for a principal target exactly when its target value occurs in the original kernel. This includes arbitrary complex preimages, since [taking the nonnegative square root of \(u u^*\)](ReturnMacSecond.lean#L49) carries a complex cube root of a nonnegative scalar to one on the self-adjoint line.
* [Forward uniqueness](ReturnMacRootCriterion.lean#L52) for all states is equivalent to the impossibility of an open nonnegative interval containing no cube. With the bound by marks the proof [finds a particular cube inside each such interval](ReturnMacRootDense.lean#L102), and [cubing is an order isomorphism](ReturnMacRootImage.lean#L92) on nonnegative states.

## What is common across the domains?

Within an accepted native frame, the earlier thermal theorem identifies decay at \(3,2\) with the property that every self-adjoint scalar is bounded above by a natural mark. This is also equivalent there to uniqueness of the inhabited radial fixed state for the compact update. The MacNeille closure in this package is a different operation on self-adjoint readings.

Under that bound [each strict gap contains a generated scalar](ReturnMacDense.lean#L115). The construction walks from a negative mark in steps of a sufficiently small reciprocal mark. Consequently [the generated probes determine every state](ReturnMacProbe.lean#L80). These are the scalars built from zero and the unit by the recovered field operations and nonnegative square roots.

[The comparison theorem](ReturnMacMatch.lean#L72) works for any two such bounded frames. The canonical comparison of their generated lines relates each state to a unique state in the other line, in both directions, up to pointwise agreement. It preserves and reflects inclusion, carries [addition](ReturnMacSumTwin.lean#L102) and [negation](ReturnMacMatch.lean#L61), and [intertwines nonnegative cubing and its inverse](ReturnMacRootTwin.lean#L78). In particular, the two root states of \(1+1\) in the examples give the same answers on corresponding generated probes. Only the second has a scalar realizing its root state.

The result constructs comparison states and has no premise asserting point completeness. It does not force the original line to contain a point for each state. In fact, [representation of every nonnegative state](ReturnMacJoin.lean#L78) in a native frame is equivalent to the preceding bounded-history test together with weak excluded middle. The [finite recording](ReturnMacRecord.lean#L52) keeps the hypotheses of these results. A field structure on all completed states, the full complex geometry on them and unconditional selection of the analytic CH²/CP² pair remain open.

## Verification

The [inventory](macneille-inventory.md) contains 92 new theorems and 10 definitions in 26 modules. All 102 declarations report empty axiom lists. The [replay](macneille-replay.log) checked 9,578 submitted declarations including 7,299 proofs plus 102 generated recursors in an empty environment at trust level zero, for a total of 9,680 declarations. A corrupted proof was rejected. The [audit](macneille-audit.json) records all reached signatures. The tests exclude Mathlib, classical choice, propositional extensionality, quotient primitives, opaque declarations and proof placeholders.

The [definitions](macneille-inputs.md) use the project’s recovered geometry and logic. The test for their dependencies excludes Nat, Bool and external arithmetic. Proofs do use natural number induction. The audited dependency sets overlap.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 45 | All ten definitions, including the link to the compact table |
| plain | 29 | Principal states, cubing, addition and negation |
| direct | 3,785 | The 95 local roots independent of concrete field model namespaces |
| weak | 3,636 | Histories, field generation, outputs and root states without a bound by marks |
| chain | 1,348 | Inverses, comparison of states, cubic order and density criterion |
| readings | 8,241 | Canonical matching, proper copy and exclusion of old inputs |
| operators | 9,410 | The joint example and finite recording |

The [earlier ledger](macneille-history.json) retains 4,908 of 7,343 historical statements, leaving 2,435 outstanding. No additional credit for these older statements is claimed. The axiom audit concerns the checked declarations, with Lean's rules still in force.

The [previous archive](ReturnComparison.zip) is pinned and included. Run the offline integrity check with

~~~sh
python3 -B check_macneille.py
~~~

Fresh elaboration requires Lean 4.29.1 and the compiled predecessors on the [recorded local search path](lean_path.txt). The kernel replay after elaboration starts with zero imports.

~~~sh
ulimit -s 65520
python3 -B replay_macneille.py
~~~
