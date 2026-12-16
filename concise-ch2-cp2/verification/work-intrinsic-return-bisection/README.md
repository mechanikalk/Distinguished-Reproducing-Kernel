# What has been selected?

The marked return law fixes both kernel formulas entry by entry. There are at least two inequivalent full solutions to that law. These claims concern different questions. A formula tells us how to evaluate a pair of points. It does not determine which points and scalar values exist.

With the recovered pairing \(h\) and the same unit throughout evaluation, the formulas are

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
\]

Here \(\operatorname{inv}_0(0)=0\) is the algebraic convention for recording the pole. Neither the pole convention nor the formal identities identify the input domain with the analytic complex ball.

The earlier proofs are in the [predecessor archive](ReturnLimits.zip) and its nested source archives. In ReturnReflexSigned.lean, rf_signed proves existence and agreement for the marked incidence law and its observation rule. In ReturnReflexDegree.lean, rf_degree tests independent natural exponents using a nonzero diagonal point and its opposite. Both exponents must be three. The observation rule and the incidence, motion and calibration requirements are substantive. Deriving them just from preservation, growth and a common unit remains open.

The [correspondence theorem](ReturnBisectClass.lean#L54) uses the earlier tn_one. Any relation total in both directions that carries one full kernel with all its outputs carries the other, the unit, arithmetic, quadrance and spread under the same correspondence. This needs no completeness test. The earlier tn_closed shows why fixing the unit matters on a given set of names. A change of unit can change both tables on those names while a symmetry relates the new pair to the old one.

## A test on the relation alone

The following is **a proposed additional property**. The current law does not imply it.

1. Recover the compact side of the incidence and an admissible unit. The [binary formulation](ReturnBisectIncidence.lean#L49) allows either input polarity. If we start with the [compact table](ReturnBisectUnit.lean#L70), its silent row [reads the unit in every column](ReturnBisectUnit.lean#L50).
2. Take the interval from the origin to that unit. The order \(a\le b\) means \(a+r=b\) for some diagonal pairing value \(r\). A [midpoint](ReturnBisectBase.lean#L47) is a point \(m\) with \(a+d=m\) and \(m+d=b\) for the same displacement \(d\). Addition and the pairing here are incidence relations.
3. Consider [any family of closed subintervals](ReturnBisectChain.lean#L48) containing the initial interval, nested pairwise, with at least one half of each member also in the family. Require exactly one point common to all the intervals.

Every finite refinement can be performed inside a recovered frame. The demand for a common point concerns the entire family at once. It quantifies over relations on the point type. It does not assume a physical evolution that visits every interval.

## Why this is the same completeness question

The [main equivalence](ReturnBisectClass.lean#L49) identifies this unmarked test, on accepted solutions, with the earlier requirement to realize all comparisons of an increasing radial history in a single value. It also [works from either table](ReturnBisectIncidence.lean#L73) and is [equivalent to the version with both unit columns](ReturnBisectTable.lean#L55).

* [Nested families and paths](ReturnBisectFamily.lean#L109) have equivalent intersection tests. In a nondegenerate interval the two halves are incomparable, so nesting forces a unique next half. [Finite traces](ReturnBisectNested.lean#L83) build a path without a choice function. If an extra interval of the original family missed the unique point of the path, one of its endpoints would be a second common point of that path.
* The path can also use [unit marks as indices](ReturnBisectMarks.lean#L48). The [correspondence](ReturnBisectIndex.lean#L50) with natural numbers is proved in a recovered frame.
* Given the earlier upper bound property, take [the supremum of the left endpoints](ReturnBisectFrom.lean#L165). Each right endpoint bounds every left endpoint. The interval widths halve, and [no positive lower bound survives](ReturnBisectFrom.lean#L72).
* Conversely, [bisect at each decided upper comparison](ReturnBisectSup.lean#L48). The upper endpoint always bounds the set. The lower endpoint stays below every upper bound. Uniqueness of the common point proves it is the least upper bound. For sequences the [logical step](ReturnBisectLogic.lean#L48) below supplies the simultaneous decision from separate decisions, giving [the converse](ReturnBisectRise.lean#L50).

There is a logical cost to the proposed test. For a predicate decided at each index, retain the upper half on a positive answer and the lower half otherwise. The common point is the origin exactly if every answer is negative. The origin test therefore implies the weak limited principle of omniscience. This decides whether all answers are negative. It need not exhibit an index with a positive answer. [The split](ReturnBisectTable.lean#L58) identifies the two parts as this decision on the geometric marks and realization of histories already decided at every probe.

## Consequences and limits

The [classification](ReturnBisectClass.lean#L77) assumes two admitted incidences and that the first passes the test. The second passes exactly when there is a correspondence of the incidences, allowing reversal of polarity. [Both full tables then match](ReturnBisectClass.lean#L86), together with the unit, arithmetic and both measurements. This proves **at most one class** satisfying the test. A solution passing it has yet to be constructed here. The argument uses no list of candidate families.

The [counterexample](ReturnBisectRecord.lean#L49) proves that two previously constructed solutions each fail the test. Their histories include the uniform unit, skew phase, square roots, thermal response, growth and retention. Even after forgetting their marks and allowing reversal of polarity there is no correspondence. Both have the scalar \(1+1\). Only one can emit it as a compact kernel value. The reason is concrete. The output must be a cube, and the first scalar domain lacks a cube root of two. The second includes such a root. Supplying that one root still leaves the second example outside the proposed class.

[Finite recording](ReturnBisectRecord.lean#L70) retains the implications and their hypotheses. Proving a conditional result inside a recording does not prove its premise.

## Verification

The [inventory](bisection-inventory.md) contains 40 new theorems and 16 definitions in 18 modules. All 56 declarations have empty axiom lists. The [kernel replay](bisection-replay.log) submitted 9,443 declarations including 7,178 proofs to an empty environment at trust level zero. With 102 generated recursors, 9,545 declarations were checked. A corrupted proof was rejected. The dependency check excludes Mathlib, classical choice, propositional extensionality, quotient primitives, opaque declarations and placeholders.

The [two input tests](bisection-inputs.md) together use 45 declarations. Their definitions require no Nat, Bool or imported arithmetic. They quantify over predicates and use Lean logic and equality. The comparison proofs still use natural number induction. The proof audit concerns these declarations and their dependencies, with Lean's checking rules in force.

The [audit](bisection-audit.json) has the signatures and the following overlapping dependency sets.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 45 | Tests on the binary incidence and the compact table |
| plain | 36 | Geometric marks and the zero test |
| direct | 7,166 | 50 new declarations independent of concrete field models |
| weak | 7,151 | Logical cost, upper bounds and transport under a given correspondence |
| chain | 7,142 | Equivalence on the input, the tables and the two kinds of paths |
| readings | 8,160 | Conditional classification and consequences |
| operators | 9,313 | Two examples and finite recording |

The [historical ledger](bisection-history.json) still retains 4,908 of 7,343 prior statements. These results do not settle the 2,435 remaining historical statements.

Run the offline checks with

~~~sh
python3 -B check_bisection.py
~~~

A fresh elaboration requires Lean 4.29.1 and the compiled predecessors on the [recorded search path](lean_path.txt). The replay then checks the submitted dependencies from an empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_bisection.py
~~~
