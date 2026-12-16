# Which restrictions belong to the two domains?

[Two explicit solutions](ReturnProdPair.lean#L49) · [Arbitrarily small gaps](ReturnProdGap.lean#L79) · [Local selection test](ReturnProdSelection.lean#L103) · [All declarations](product-inventory.md)

## What the diagonal readings generate

Within each native solution, the [compact diagonal and the reciprocal diagonal inside the open ball](ReturnProdLine.lean#L48) have exactly the same values. Closing either set under differences gives [exactly the self-adjoint scalar line](ReturnProdLine.lean#L58). This is a statement about **which scalars the readings generate**. The readings can skip individual scalars.

For \(x\ge 0\), take \(t=x/6\) in the recovered scalar line. The [finite difference identity](ReturnProdSix.lean#L48) is
\[
 D(t)=[(t+3)^3-(t+2)^3]-[(t+2)^3-(t+1)^3]=6(t+2).
\]
Hence \(D(t)-D(0)=x\). The [shift by two](ReturnProdSix.lean#L93) ensures all the cubed inputs are at least one. Every cube used is available on each actual diagonal. Negative scalars follow by subtraction from zero. Division by six occurs only in the proof that suitable input points exist. Any set containing the readings and closed under differences already contains the result. Conversely, every diagonal value is self-adjoint and differences preserve self-adjointness.

The [argument](ReturnProdSix.lean#L129) starts with the marked law, the start conditions, native return and the two observation laws. It needs no bound by unit marks or completeness assumption. Thus a proper subfield of the self-adjoint line cannot accommodate the whole diagonal. This does not determine a unique ground field across solutions or classify the off-diagonal values on the open ball.

## A scalar and the inputs that produce it

The two examples are **two choices of scalar field**. Each supports both the compact cubic and its reciprocal partner. Write \(S(F)\) for closure of an ordered ground field under nonnegative square roots. The first example uses \(S(\mathbb Q)[i]\), the second \(S(\mathbb Q(\sqrt[3]{2}))[i]\). Both use the usual conjugation on two coordinates. Their self-adjoint lines are the corresponding \(S(F)\). The earlier construction is in the [pinned predecessor](ReturnMacneille.zip).

Both planes contain \(2=1+1\). For the compact and interior reciprocal diagonals to output 2, the respective **squared** radii have to be

\[
 A=\sqrt[3]{2}-1,\qquad B=1-\frac{1}{\sqrt[3]{2}}.
\]

[The joint example](ReturnProdPair.lean#L49) proves that both radii exist as comparison states in both planes. Their comparisons against generated scalars agree across the two planes. The first plane represents neither radius by a scalar. The second represents both, and every point giving either diagonal value 2 in the second plane lies outside the copy of the first. The first plane embeds properly into the second with its comparisons and both tables.

The [small-gap theorem](ReturnProdGap.lean#L79) gives a second, independent test. In **each** example, for every positive scalar ceiling \(y\), there are comparison radii \(A,B\le y\) with the same comparison output and neither radius represented by a scalar. This statement does not require the common output itself to be principal. The proof uses the finite growing history in each example to obtain a missing state and rescales it.

## Products, inverses and roots

A comparison state is an inhabited bounded set of self-adjoint readings containing exactly those readings below every upper bound of the set. It is principal if its members are exactly the readings below one scalar. A nonnegative state contains zero. Equality throughout these results is agreement on all members.

The [product](ReturnProdBase.lean#L48) closes products of **nonnegative** members under the same upper-bound comparisons. The operation uses the multiplication recovered from incidence. Multiplying arbitrary members of two lower sets would also multiply their negative tails.

* In a marked frame with the recovered law and start conditions, the product [extends scalar multiplication](ReturnProdBasic.lean#L72), is [commutative](ReturnProdAssoc.lean#L48) and [associative](ReturnProdAssoc.lean#L114), [distributes over addition](ReturnProdDist.lean#L53), and has [unit](ReturnProdBasic.lean#L84) and [absorbing zero](ReturnProdRadius.lean#L52). Every nonnegative comparison state has a [unique nonnegative square root](ReturnProdSquare.lean#L64).
* With the self-adjoint line bounded by unit marks, the [triple product](ReturnProdCube.lean#L90) agrees exactly with the previous cube comparison test. This supplies unique nonnegative cube roots as well. [Generated comparisons](ReturnProdTwin.lean#L100) preserve products. In the native return frame the preceding thermal theorem identifies the bound by marks with decay at the ratio \(3/2\).
* [A two-sided inverse](ReturnProdCancel.lean#L80) exists and is unique under that bound exactly when the state contains a strictly positive scalar. [Necessity](ReturnProdWitness.lean#L50) needs no bound by marks. [Inversion preserves and reflects principality](ReturnProdPrincipal.lean#L67).

## What each domain admits

The [simultaneous equations](ReturnProdRadius.lean#L104) are written without subtraction or division as primitives. With \(V\) the common output, \(U\) the compact factor and \(W\) the positive gap to the unit boundary, they say

\[
 U=1+A,\quad W+B=1,\quad UW=1,\quad U^3=V,\quad W^3 V=1 .
\]

For nonnegative comparison states under the bound by marks, the projections of this one relation are exact.

| Quantity specified | Necessary and sufficient condition |
| --- | --- |
| [Compact squared radius](ReturnProdChannels.lean#L90) \(A\) | Any nonnegative state |
| [Interior reciprocal squared radius](ReturnProdBoundary.lean#L51) \(B\) | Nonnegative with an actual scalar upper bound strictly below 1 |
| [Common output](ReturnProdChannels.lean#L79) \(V\) | Nonnegative and containing 1 |

The output [determines all four other states uniquely](ReturnProdUnique.lean#L48). The relation [forces](ReturnProdGap.lean#L51) \(B=AW\), hence \(B\le A\). [Matching outputs](ReturnProdMatch.lean#L80) give matching factors and radii across frames with the same generated comparisons. The two radii and two factors [are principal together](ReturnProdUnique.lean#L64).

The [link to actual kernel readings](ReturnProdUnique.lean#L78) uses a native return frame and the two observation laws. For a self-adjoint scalar target \(d\ge1\), the compact radius is principal exactly when an original compact point gives \(d\) on the diagonal. The reciprocal radius is principal exactly when an original **interior** point does so on the other diagonal. The result concerns radial data. It does not construct a complex plane of completed points or classify arbitrary off-diagonal interior values.

## A local test of selection

Fix **any** positive scalar \(y\). The [window theorem](ReturnProdWindow.lean#L99) shows that representing every nonnegative state bounded by \(y\) is equivalent to representing every nonnegative state. The proof [rescales](ReturnProdWindow.lean#L71) each bounded state into the unit interval and then below \(y\). It [undoes the scaling](ReturnProdWindow.lean#L51) using inverses of original scalars. It needs no bound by unit marks. The same equivalence holds for the [whole open ball](ReturnProdWindow.lean#L107).

The [local test](ReturnProdSelection.lean#L48) asks for this representation property in one recovered compact frame at one strictly interior positive ceiling. For any formal solution, passing it is equivalent to each of the following.

* [Every bounded family of points](ReturnProdSelection.lean#L93) has a point with exactly the same upper comparisons.
* [Every bounded growing history](ReturnProdSelection.lean#L83) has such a point **and** weak excluded middle holds, \(\forall P,\ \neg P\lor\neg\neg P\).

[Conditional classification](ReturnProdSelection.lean#L103) follows. Given one formal solution passing the test, a second passes exactly when there is a correspondence carrying the incidence, unit, operations, both kernels, quadrance and spread. The proof uses no enumeration of four families. [Both exhibited histories fail](ReturnProdSelection.lean#L96) the local test. Its derivation from the return law alone is therefore ruled out for those formal conditions. No existence of a solution passing the test is asserted here.

Two different logical issues arise even at the level of nonnegative states.

* [Comparability of every pair](ReturnProdLogic.lean#L117) and [decidability of equality to zero](ReturnProdLogic.lean#L77) are each equivalent to weak excluded middle.
* Under the bound by marks, [inverting every state merely unequal to zero](ReturnProdApart.lean#L182) is equivalent to eliminating a double negation on existence for [increasing sequences of stable propositions](ReturnProdApart.lean#L54). Here stable means \(\neg\neg P\to P\). The [finite bound formulation](ReturnProdApart.lean#L166) is also proved. An explicit positive member avoids invoking that search principle.

The logical principles occur as propositions in proved equivalences. The [finite recording](ReturnProdRecord.lean#L52) retains the hypotheses of the statements it records. Recording a conditional proof does not discharge its antecedent.

## Verification and scope

The [inventory](product-inventory.md) lists 107 theorems and eight definitions in 27 modules. All 115 report empty axiom lists. The [kernel log](product-replay.log) reports 9,795 submitted declarations, including 7,484 proofs, and 102 generated recursors. The replay checked 9,897 declarations at trust level zero with zero imports into the replay environment. It rejected a corrupted proof. The [audit](product-audit.json) includes the signatures of all submitted declarations. The check excludes Mathlib, classical choice, propositional extensionality, quotient primitives, opaque declarations and proof placeholders.

The [input inventory](product-inputs.md) traces the six definitions of the product, its factors and the simultaneous equations. The two additional definitions name the search and local representation tests. Dependency sets overlap.

| Audit key | Size | Scope |
| --- | ---: | --- |
| basis | 49 | Six arithmetic and diagonal definitions |
| plain | 42 | Product and positive membership |
| weak | 1,177 | Basic product laws, square roots, cube tests, logical comparisons and rescaling |
| chain | 1,437 | Inversion, cancellation, uniqueness, transport and the search principle equivalence |
| line | 2,975 | Exact scalar line from either diagonal without the bound by marks |
| readings | 3,207 | Exact range, boundary and native diagonal witnesses |
| direct | 7,056 | 107 local declarations independent of the concrete field model namespaces |
| operators | 9,656 | Joint example, small gaps, local classification and recording |

The first three sets exclude Nat, Bool and external arithmetic. The line theorem also excludes Nat and external arithmetic. It reaches Bool through the signed domains. Other proofs use natural number induction. The bound by marks is excluded from the weak set. The local representation test and search principle are excluded from the basic product laws and the diagonal range results.

The [historical ledger](product-history.json) retains 4,908 of 7,343 earlier statements. The other 2,435 remain outstanding. No new historical credit is claimed. This is a check of formal dependencies within Lean. The rules of the kernel remain in use. The completed arithmetic here concerns nonnegative states, and full signed and complex multiplication on the completion and unconditional analytic CH²/CP² selection remain open.

The [previous archive](ReturnMacneille.zip) is included. Run the offline checks with

~~~sh
python3 -B check_product.py
~~~

Fresh elaboration uses Lean 4.29.1 and the compiled predecessors on the [recorded local search path](lean_path.txt). To regenerate the combined proof in memory, replay it and compare the saved evidence, use

~~~sh
ulimit -s 65520
python3 -B replay_product.py
~~~
