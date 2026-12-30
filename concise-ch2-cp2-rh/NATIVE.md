# Arithmetic from contact motions and the returned tables

[Central weights on the compact grid](BANDS.md) gives the square count and cubic sum at each finite level. The [proof from the datum](RHBandReturn.lean#L75) constructs all six phases and tests exactly which signed weights act trivially.

[One column tests the projection](OPERATORS.md). The projection onto \(A\) along the polar of \(B\) is always idempotent when the mixed entry is nonzero. On the compact face it is self-adjoint exactly when it does not increase the squared norm of \(B\). The [proof from the datum](RHOperatorReturn.lean#L41) also derives finite matrix identities for arbitrary finite sets of labels.

[What pair measurements leave out](PROJECTORS.md) gives two compact triangles with the same three pair moduli and disjoint characteristic roots. Their three-projector traces distinguish them. The [return proof](RHProjectorReturn.lean#L20) derives closed-walk traces, the unique centering scalar, and commutator spread on both signs. The [Gram proof](RHGramReturn.lean#L102) derives the three-point cubic independently of the kernel power.

[Exact motion and the common unit](AUTOMORPHY.md) compares two independent moves between the same endpoints, one on each face. If their squared scale factors agree, both factors are one in squared magnitude. A single action then realizes the move on both original tables. The [proof from the datum](RHAutomorphyReturn.lean#L76) also distinguishes preservation of the entire affine chart from preservation of the open ball.

[Recovering the tables from curvature](CURVATURE.md) gives a second calculation of three. The [Ricci weight](RHCurvatureWeight.lean#L86) comes from the change of the chart, before any comparison with an area or a power. Positivity [recovers the open ball](RHMetricDomain.lean#L69). Two trace comparisons [recover an inverse column](RHRicciColumns.lean#L67) at a regular pair, and the [reconstruction theorem](RHCurvatureReturn.lean#L52) returns every entry of both tables at a recovered frame. The [recorded equivalence](RHCurvatureReturn.lean#L76) includes the shared geometry needed for the reverse implication.

[The determinant calculation](DENSITY.md) derives the cubic from the change of two columns in the recovered plane. The [power selection theorem](RHAreaSelection.lean#L63) starts from the contact datum. The [joint theorem](RHChartReturn.lean#L85) then identifies both tables, proves the weight and density laws and records the equivalence with a [single-table presentation](RHAxisHeightReturn.lean#L63).

[The moving frame and its sections](FRAMES.md) give a second quarter-turn, determined by the anchor and the frame determinant. The [proof from the datum](RHFrameReturn.lean#L72) supplies a shared action on the raw tables. It proves the skew-adjoint and self-adjoint laws, exact four-event return on the finite section span, and the existence of an admitted predecessor for every such state. It also [rules out simultaneous rescaling](RHRawScale.lean#L98) of the two raw diagonal readings.

For the joint result see [one model for the theorem inventory](#one-model-for-the-theorem-inventory) and the [register of applications](verification/native/applications.tsv). The independent [return from four readings](#reading-arbitrary-pairs-and-recovering-the-datum) accounts for scalar separation. The [frame recovery](#recovering-the-frame-from-the-tables) explains which geometric tests yield the two inverse turns at a specific unit. A [three-point example](#how-far-the-readings-go-on-their-own) separates them from the recording rule.

Start with the [forward theorem](RHNative.lean#L71), its [converse](RHNative.lean#L79) and the [constructed model](RHNative.lean#L89). The only premise of the forward theorem is `Concise.ContactInput.datum Q` on a relation `Q`. It recovers a unit, an origin and two tables. It records the shared geometry, the arithmetic below, and the rule for reading further records. The model theorem has no parameters or premises.

This branch builds on signed modular commit `77923b8e59525c5efb65dda1de41e2c162833c87`. It can be checked with **none of the previous spectral Lean files present**. No spectral recurrence, differential operator, Casimir, prime transfer, zeta function or zero set enters the construction.

[Two-point bounds](BOUNDS.md) recover the determinant sign, the real trace bound and their common equality case on both returned tables. The [result from the datum](RHBoundLaws.lean#L68) also gives the compact disk of entries, the ball range and the individual normalized overlaps.

[Closed walks](CYCLES.md) recover the normalized product on each table. Inserting a reflected point in a two-edge walk preserves its reading exactly at zero mirror quadrance. The [proof from the datum](RHCycleLaws.lean#L77) treats arbitrary finite closed walks on their stated domains.

[The coordinate mirror](REVERSAL.md) measures two relative phases with one compact quadrance. It also gives the exact sum of three squared minors. The [construction](RHReversalLaws.lean#L68) and [both outcomes of the test](RHReversalLaws.lean#L25) use the same frame and tables.

[The line and pencil proofs](PENCILS.md) construct a cross-ratio for every scalar. The polar pencil gives its adjoint on both signs. In particular, the recovered quarter-turn reads back as its distinct negative. The [model](RHPencilLaws.lean#L142) carries this law on the same tables as the projective and bisector laws.

[The bisector proof](BISECTORS.md) connects zero compact quadrance with equality of incidence columns. The [model](RHBisectorLaws.lean#L105) carries projection, projective geometry and the signed bisector laws together.

[What the full incidence column recovers](PROJECTIVE.md) proves that two vectors agree against every incidence probe exactly when they differ by a nonzero scalar. The [signed readings](RHPolarRows.lean#L119) descend to these columns. The [volume classification](RHVolumeClass.lean#L103) derives the common scale from one frame reading. The [joint model](RHProjectiveLaws.lean#L105) realizes the projective and projection laws together.

[Quadrance to a polar](PROJECTION.md) follows on the same frame. The [projection laws](RHProjectionLaws.lean#L96) give the signed residual and the spread between sides. The compact minimum is attained even when projection gives the zero vector. [A closed theorem](RHProjectionLaws.lean#L104) realizes all four laws in one model.

## Which comes first?

**The relational geometry comes first.** The datum specifies contacts, alignments, a marked frame and how motions carry comparisons. It names no counting system, field or lattice. The modular proof obtains addition from the comparison rules and multiplication from paired movements. Both are relations on the original carrier.

There are two useful orders of construction.

* To **describe coordinates**, the proof starts with the origin and repeatedly adds the recovered unit. It allows additive opposites to get signed counts. Two signed coordinates then describe the Gaussian lattice.
* To **generate points**, start at the origin and change only the allowed moves. The [theorem from the datum](RHNative.lean#L129) supplies a single frame and proves all three descriptions together. No coordinates are needed in the movement rules.

Write \(M\) for the frame move and \(H\) for a motion passing the interchange test below. Each line includes the starting point and every point obtainable by finitely many allowed steps.

| Moves from the origin | Exact set | How the set sits inside the full walk |
|---|---|---|
| Repeat the [forward instruction](RHNumbers.lean#L20) | [Counts, including zero](RHNumbers.lean#L53) | [Nonnegative part of the fixed axis](RHNumbers.lean#L113) |
| Allow \(M\) and \(H\) applied twice as one move | [Signed integers](RHNumbers.lean#L74) | [Points fixed by conjugation](RHNumbers.lean#L99) |
| Allow \(M\) and individual steps of \(H\) | [Gaussian integers](RHReach.lean#L67) | The full walk |

The forward instruction tests whether \(M\) takes the unit back to the origin. If it does, take two \(H\) steps before \(M\). Otherwise use \(M\) directly. The [step theorem](RHNumbers.lean#L23) proves that either way the point advances by exactly the unit. Intermediate positions inside a compound move are not endpoints.

Both inclusions are [strict](RHNumbers.lean#L125). The opposite of the unit is a signed integer outside the counts, and \(i=H(e)\) belongs to the lattice outside the signed integers. Nonnegativity uses squares of fixed scalars from the ambient geometry. For instance, the square root witnessing nonnegativity of \(2\) need not belong to the lattice.

Thus the lattice is the whole discrete orbit for the specified moves. It is neither the input to the geometry nor the full collection of scalars. The proofs of the count and integer walks do not depend on the definition of the Gaussian lattice. The identifications of those walks with the ordered and fixed parts of the lattice are separate results.

## Begin with two moves

Start with the mark \(e\) and origin \(o\) obtained from the datum. The datum specifies what it means for two motions to act together. Each motion reaches every point, acts everywhere and preserves alignment with every axis. Acting on the two arguments of a contact must carry it to a contact. A row lists all contacts of a point.

1. Find a row different from the mark's row that a paired motion interchanges with the mark. A single motion must take \(e\) to \(n\) and \(n\) back to \(e\).
2. Take any paired motion \(H\) that goes from \(e\) to this \(n\) in two steps. Its partner may differ from \(H\).
3. Start at \(o\). At each step apply either \(H\) or the frame move \(M\) that takes \(o\) to \(e\).

The [mark test](RHMotion.lean#L20) and [forward walk](RHReach.lean#L20) can be stated before any arithmetic. The walk is the least set containing \(o\) closed under the two forward moves, expressed by quantifying over all such sets. It has no instruction to add, negate, multiply or take inverse steps.

The geometry [supplies a motion](RHMotion.lean#L41). The interchange [identifies the additive opposite](RHMotion.lean#L31) of the mark. Write \(i=H(e)\) on the scalar axis. The proof [recovers multiplication by \(i\)](RHMotion.lean#L46) with \(i^2=-e\). [Four steps](RHMotion.lean#L53) return every row, with no earlier return on a nonzero row. Iterating \(H\) from \(e\) [visits precisely the units](RHMotion.lean#L70), in the order \(e,i,-e,-i\).

The [frame calculation](RHReach.lean#L38) gives one law on all inputs. Either \(M(x)=x+e\) or \(M(x)=e-x\), up to row agreement. In the second case, first applying \(H\) twice recovers the same unit translation. Three turns before a translation and one after it rotate its direction. This supplies translations along the other axis and their opposites. In the proof, the allowed translation directions are exactly what lets us use the induction principle for the lattice.

The [reachability theorem](RHReach.lean#L67) gives both inclusions

\[
  \operatorname{Walk}(M,H,o,z)
  \quad\Longleftrightarrow\quad
  z=a+ib\quad\text{for signed internal counts }a,b.
\]

For example, from \(o\) the frame move gives \(e\), and a turn gives \(i\). In the translation case one more frame move gives \(e+i\). In the reflection case two extra turns before the frame move give the same point. This is the denominator of the first prime node below.

The [joint result](RHOrbit.lean#L125) covers every qualifying root and every compatible frame move at the recovered marks. For a paired motion, allowing all names of each output row gives a graph. The mark test is [equivalent](RHOrbit.lean#L20) to selection of that graph by the compact table. The joint result proves the same equivalence for the partner table. It also identifies the walk with the sums of symmetries below.

## Are quarter-turns required?

**The datum forces a pair of inverse quarter-turns.** The [direct theorem](RHMotion.lean#L155) starts with the contact datum alone. For the recovered mark \(e\) there are exactly two possible first images under the two-step interchange rule. Any two such motions taking \(e\) to different images undo each other on every row. Taking the same motion four times returns every row, and one, two or three steps cannot return a nonorigin row. This classifies the images of the mark, allowing a row to have more than one name.

The word `turn` in the original definition only requires a surjective, everywhere-defined relation preserving contact in both directions. There is no period condition in that clause. The stronger result uses the whole frame and its return conditions. It makes no claim about what follows from equality of two arbitrary kernels alone.

The [recorded orientation theorem](RHNative.lean#L141) takes only the relational datum. For the recovered unit and origin it supplies two distinct scalar values \(i,j\) and proves

\[
 i^2=j^2=-e,\qquad j=-i=i^*,\qquad ij=e.
\]

The [classification](RHOrbit.lean#L156) has three parts.

1. The only scalars whose square is the opposite of \(e\) are \(i\) and \(j\). On the separated scalar axis these are literal equalities.
2. The images of \(e\) under motions passing the interchange test are exactly these two values. Each is realized.
3. Both tables select exactly the two multiplication graphs, up to pointwise equivalence. The graph comparison treats different names for the same row consistently.

The existence argument is important here. In the recovered frame, every nonzero point of the marked axis can be reached from the mark in two steps of a paired motion. Apply this result to the opposite of the unit. The resulting motion squares to negation, so four steps return every row, with no earlier return away from the origin. The [root existence proof](RHMotion.lean#L41) and [period proof](RHMotion.lean#L53) do not take a four-periodic symmetry as input.

The `turns` replay checks the direct theorem separately. Its statement uses contact relations and equality. Its proof uses the recovered addition and multiplication graphs. The audit excludes the internal count predicate, signed integers, Gaussian lattice, Lean natural numbers and the period-four table filter from those dependencies. The more comprehensive recording theorem also uses the joint proof, which includes arithmetic.

The table predicate `TableSelected` asks which central actions have exact period four. That period is part of the question about the tables. Its use as a filter by itself would not prove existence. The separate geometric argument above supplies the actions. There is no claim that every admissible motion is a quarter-turn or that every evaluation has to apply one.

## Reading the same lattice on the two tables

Which scalars act centrally on both tables and have adjoint equal to themselves or to their negative?

Here central means that the scalar action preserves the table and every table symmetry preserves the graph of that action. We take the finite sums of these scalars. [The two definitions](RHGeneration.lean#L21) use only the recovered operations and the tables. In particular the generating condition never mentions a lattice, a rotation angle, a prime or a norm value.

Write \(e\) for the recovered unit and \(o\) for the origin. Let \(u^*\) denote the scalar adjoint. Central action on both tables [is equivalent](RHCenter.lean#L19) to \(u u^*=e\). Consequently

* if \(u^*=u\), then \(u^2=e\),
* if \(u^*=-u\), then \(u^2=-e\).

The first condition gives \(e,-e\). The second gives \(i,-i\) for any one of the recovered quarter turns \(i\). The geometry [produces a turn](RHLattice.lean#L25), and the sign ambiguity [does not change the lattice](RHLattice.lean#L110). The [phase theorem](RHGeneration.lean#L31) proves the converse as well.

The [generation theorem](RHGeneration.lean#L65) proves, for each such \(i\),

\[
     z\text{ is a finite nonempty sum of these symmetries }
     \quad\Longleftrightarrow\quad
     z=a+ib\quad\text{for signed internal counts }a,b.
\]

Zero already occurs as \(e+(-e)\). The forward direction uses closure under addition. In the other direction, a set containing all phases and closed under addition contains the opposites of all the sums it generates. Its contents then include the whole integer span of \(e,i\).

**Scope of selection.** The two-step interchange test is a construction from the available motions. Its existence and the independence of the resulting lattice from the allowed choices are proved. The proof does not say every motion passes the test. There is a [counterexample in every recovered geometry](RHOrbit.lean#L75). Given \(i\), take \(a\) with \(a^2=i\). The proof derives \(aa^*=e\), simultaneous contact preservation and central action on both tables. Yet \(a\) lies outside the lattice. If it belonged, its norm would make it a lattice unit, and squaring such a unit gives only \(e\) or \(-e\). Thus general central symmetry alone admits strictly more points.

## What the arithmetic gives

[Signed counts](RHWhole.lean#L17) use successor by the recovered unit and additive inversion. They are closed under addition and multiplication. Their squares are internal counts. The [lattice](RHLattice.lean#L21) is the least additive subgroup containing \(e,i\). Multiplication and conjugation preserve it. The [coordinate theorem](RHNorm.lean#L88) gives literal uniqueness on the separated scalar axis. For \(z=a+ib\), [the norm calculation](RHNorm.lean#L107) gives \(N(z)=zz^*=a^2+b^2\). The norm is multiplicative.

The scalars with inverses in the lattice are [exactly those with norm one](RHUnits.lean#L42). They are [precisely the four phases](RHUnits.lean#L70). This distinguishes invertibility in the lattice from invertibility on the recovered scalar axis.

### Denominators and the first prime node

A [node](RHProjection.lean#L26) retains its ball point \(x\), full numerator \(p\), and nonzero Gaussian denominator \(q\), with \(qx=p\). The numerator coordinates are read by the recovered pairing. We use a [Bézout certificate](RHProjection.lean#L19) for reduction. The two numerator coordinates and denominator must generate the unit under sums and Gaussian multiples. The proof works directly with finite closure. The division and factorization theorems below are independent of this certificate.

* [Every nonzero denominator occurs](RHProjection.lean#L140). A unit represents the origin. For a nonunit use numerator \((1,0)\). The proof derives the ball condition from the positive predecessor of \(N(q)\).
* [Two certificates for one point](RHProjection.lean#L89) give the same denominator class. A single lattice unit carries the entire numerator and denominator to the other presentation. The [reduction proof](RHReduce.lean#L55) constructs such a certificate from any presentation of a ball point with lattice coordinates and nonzero lattice denominator.
* [The projected prime equation](RHPrime.lean#L79) requires a nonzero nonunit whose ordered factor classes can only be \(([1],[q])\) and \(([q],[1])\). Both classes occur by the unit law. They are distinct by the nonunit requirement. This is [equivalent to irreducibility](RHPrime.lean#L86) and [independent of the presentation](RHPrime.lean#L104).

For a concrete calculation, the [first prime node](RHArithmetic.lean#L20) has

\[
  q=e+i,\qquad qx=e,\qquad N(q)=2,\qquad \Delta_-=1.
\]

Every factorisation of the second internal count has a unit factor. Multiplicativity of the norm therefore makes \(q\) irreducible. On the same two tables the Lean statement supplies \(k=K(x,x)\) and \(l=L(x,x)\) with

\[
                     l=2^3,\qquad lk=3^3.
\]

In conventional notation these readings are \(8\) and \(27/8\). The proof uses the cubic equations and the recovered unit directly. It does not import fractions. [The mixed pairing calculation](RHNodes.lean#L48) retains off-diagonal cells for general pairs.

## How the reachable set recognizes primes

Let \(S\) be the set reached from \(o\) by the two moves. For **any** first component \(A\) of a paired motion consider its [whole image](RHImages.lean#L22)

\[
 A(S)=\{y:\exists x\in S,\ A(x,y)\}.
\]

The same comparison of sets gives three results. In the table, \(q\) is the image of \(e\) under \(A\).

| Observation | Recovered meaning |
|---|---|
| \(A(S)\subseteq S\) | [The mark image belongs to \(S\)](RHImages.lean#L44). |
| \(A(S)=S\) | [The mark image is one of the four lattice units](RHImages.lean#L68). |
| \(A(S)\subsetneq S\), with no paired image of \(S\) strictly in between | [The mark image satisfies the prime equation](RHImmediate.lean#L37). |

The second row also recovers the choice of rotation. Among motions giving the whole set back, [the ones that fail to return the mark in two steps](RHStrata.lean#L20) are exactly the roots used in the walk. This statement holds once the walk is built. It does not prove uniqueness of the walk among all conceivable constructions.

The [last test](RHImmediate.lean#L22) mentions only contact motions and inclusions. It compares images of the same \(S\). Arbitrary subsets would give a different condition. Its proof rests on [the reversal of order](RHImages.lean#L54). If \(C(e)=c\), then

\[
 A(S)\subseteq C(S)\quad\Longleftrightarrow\quad
 q=cu\text{ for some }u\in S.
\]

A factorization into two nonunits therefore places a strict intermediate image between \(A(S)\) and \(S\). Conversely a strict intermediate image yields two nonunit factors. The proof decides unit status by comparing the recovered norm to the unit. It needs no general principle of excluded middle. The [converse construction](RHImmediate.lean#L82) supplies a motion for every solution of the prime equation.

### Division and the product law

Every ingredient of division is derived. The proof uses the [signed arithmetic](RHWhole.lean#L17), [conjugation](RHNorm.lean#L70) and [norm](RHNorm.lean#L107) already recovered from the frame.

1. For \(b\ne 0\), set \(d=N(b)\). [Divide each signed coordinate](RHRound.lean#L74) of \(b^*a\) by the positive count \(d\), rounding to a nearer multiple. Either answer at a tie suffices.
2. A centered residue \(r\) satisfies \(2r^2<d^2\) by [an identity of counts](RHRadius.lean#L18). Thus the [sum of both squared errors](RHRadius.lean#L61) is smaller than \(d^2\).
3. With the resulting quotient \(q\) and remainder \(v=a-bq\), the error is \(b^*v\). Cancelling \(d\) from \(dN(v)<d^2\) proves [division with remainder](RHDivision.lean#L52).
4. [Strong induction on internal counts](RHDescent.lean#L21) now supplies a [common generator](RHGCD.lean#L25). It divides both inputs and belongs to every set containing them closed under addition and lattice multiples. In particular, every common divisor divides it.
5. For an irreducible \(p\), either \(p\) divides \(x\), or \(p,x\) generate the unit. In the latter case, if \(p\) divides \(xy\), it divides \(y\). The [product theorem](RHGCD.lean#L88) gives the converse too, under the nonzero and nonunit conditions.

There is a second way to state this result without naming multiplication or a divisor. Take a proper paired image \(T\) of the reachable set \(S\). For every paired motion carrying \(S\) into itself, either its whole image lies in \(T\), or every point that enters \(T\) started in \(T\). The [equivalence](RHTranslate.lean#L69) identifies this condition with the absence of an intermediate image. The [contact statement](RHNative.lean#L106) derives the equivalence and an example from the datum alone.

### Prime factorizations in either orientation

The [record from the datum](RHNative.lean#L149) contains the two possible rotations and the [factorization laws](RHUnique.lean#L140) for every such rotation. The proof works directly with the recovered lattice. All counts, including the exponents, are points of the original carrier.

1. **Find a factor.** If \(z=xy\ne 0\) and \(y\) is a nonunit, [the norm drops](RHFactors.lean#L19) from \(z\) to \(x\). Each signed coordinate of \(x\) has magnitude [at most the norm of \(z\)](RHBounds.lean#L58). The [bounded search](RHSearch.lean#L82) checks candidate divisors using the common generator and a unit test. A nonunit either [splits into two nonunits or satisfies the prime equation](RHSplit.lean#L35).
2. **Build a product.** Strict descent gives [induction by adjoining one prime at a time](RHSplit.lean#L90). A [factorization](RHFactorization.lean#L27) starts with a unit and takes finitely many prime steps. Each step adds one to the count for every prime associated to the new factor. The [existence proof](RHFactorization.lean#L33) works for every nonzero lattice point. Units admit the empty product with all counts zero. No such product gives zero.
3. **Check the count independently.** For a prime \(q\), [its order at \(z\)](RHValuation.lean#L18) counts the copies of \(q\) one can remove until it no longer divides the remainder. This count is [unique](RHValuation.lean#L49). It [agrees with the product count](RHFactorization.lean#L71) and [adds under multiplication](RHUnique.lean#L29).
4. **Compare the products.** Two factorizations of the same point have [identical counts](RHFactorization.lean#L97), even when constructed with opposite turns. More generally, [the counts agree exactly when the two points differ by a unit](RHUnique.lean#L108). The comparison is pointwise on prime representatives and counts. No representatives of quotient classes are chosen.

For example, \(1-i=(-i)(1+i)\), so the two choices of turn give the same prime class for this factor. Multiplying them gives \(2\), with count two in that class. The general proof uses recovered operations and finite closure under the indicated steps. It gives existence in Lean's logic, without an executable factorization program for arbitrary contact relations.

### From independently chosen counts back to one image

A [prime count assignment](RHEulerData.lean#L21) specifies a single recovered count for every Gaussian prime, constant across associates and nonzero on only finitely many prime classes. It uses a graph so there is no global choice of representatives. The definition makes no reference to a product, its divisors, an enumeration of the classes or an order for removing factors.

Every factorization [gives such an assignment](RHEulerData.lean#L49). Conversely, [insert the prescribed power](RHEulerProduct.lean#L20) of each new class. This leaves all other counts unchanged. Induction on finite support [constructs a nonzero denominator](RHEulerProduct.lean#L47), starting at the unit for the empty support. [Two representatives give the same assignment](RHEuler.lean#L33) exactly when they describe the same image of the walk, even across opposite choices of the turn. Multiplication [adds the counts](RHEuler.lean#L44). The [result from the datum](RHEuler.lean#L107) records both directions on the same tables. This identifies the indices used in a formal Euler expansion and an enumeration by images. It assigns no analytic weights.

For a product of two primes the [immediate predecessor images](RHPrimeParents.lean#L45) are exactly the two prime images, possibly coincident. The [norm of a prime](RHNormFibre.lean#L19) determines its class up to conjugation. The [count of a prime in a norm](RHNormFibre.lean#L46) is the sum of its counts and its conjugate's counts in the original mark. This doubles the count for a prime associated with its conjugate. [Equal norms imply equal path lengths](RHNormFibre.lean#L57) because taking the norm doubles the length. These proofs use the internal divisibility and conjugation laws, independently of any classification of rational primes.

### Counting prime steps from contacts

The [contact theorem for depth](RHNative.lean#L159) starts with the datum. Write \(S\) for the walk and \(R\) for its forward instruction. Consider the walk's paired images inside \(S\). Mark a full image with the origin. Whenever an image passes to an immediate proper subimage, apply \(R\) once to the point keeping count. The [definition of depth](RHDepth.lean#L31) uses these instructions alone.

For example, take \(p=1+i\). The images along the chain are

\[
 S\ \supsetneq\ pS\ \supsetneq\ p^2 S\ \supsetneq\ p^3 S.
\]

The respective depths are \(0,1,2,3\). There is only one immediate predecessor image of \(p^3 S\), namely \(p^2 S\). A repeated prime adds to the depth at each step but contributes just one distinct predecessor at the end.

The [proof of the depth laws](RHLevels.lean#L85) has four parts.

1. A [cover](RHCovers.lean#L19) means that every paired image between the two endpoints equals one of them by mutual inclusion. The [cover theorem](RHCovers.lean#L26) proves this is exactly multiplication of the parent mark by a prime.
2. Every nonzero mark in \(S\) has a depth, and every chain of covers to its image has the same length. [Removing a specified prime](RHGrade.lean#L61) works even if it was introduced earlier in a different factorization. The [depth comparison](RHDepth.lean#L74) identifies the result with the total prime count. It [adds under multiplication](RHGrade.lean#L118) and [survives reversing the turn](RHGrade.lean#L113).
3. Each nonzero point has [finitely many prime divisor classes](RHSupport.lean#L43). For \(px=qy\ne0\), the [cofactor theorem](RHCofactor.lean#L18) says \(p,q\) differ by a unit exactly when \(x,y\) do. This gives a [finite enumeration of all immediate predecessor images](RHLevels.lean#L49), by disjoint classes of marks. No global choice of representatives enters the proof.
4. To prove a property of every nonzero walk point it now suffices to establish it at each point given its truth at all immediate predecessors in the walk. This [induction principle](RHDepth.lean#L97) requires no supplied ordering or count function.

The [recorded laws](RHLevels.lean#L116) apply to every compatible frame move and both orientations. The audit checks that the statement about contacts contains no arithmetic and that the definition of the total prime count is independent of the definition of depth.

### Reading a point without giving its denominator

For a point \(x\), [form the set](RHClearing.lean#L24) \(D_x\) of marks \(s\in S\) passing the following test. For every paired motion sending \(e\) to \(s\) and \(x\) to \(v\), the two probes \(e,f\) at \(v\) must each have a matching value in \(S\). A [match](RHClearing.lean#L19) for probe \(y\) with value \(a\) means that every further paired motion \(B\) gives the same answers to \(Q(v,B(y))\) and \(Q(a,B(e))\). Lean quantifies over relational outputs throughout. No motion sends the mark to the origin, so the universal test includes the origin.

The definition uses the marked frame and \(S\), with no proposed numerator, denominator or arithmetic operations. For a point with a certified presentation \(qx=p\), Lean proves

\[
     D_x=qS,\qquad
     D_x\text{ is an immediate image}\ \Longleftrightarrow\
     q\text{ satisfies the prime equation}.
\]

* [The first result](RHClearing.lean#L66) recovers every multiple of the denominator. Only the original presentation requires a Bézout certificate. The tested mark can be any multiple, including zero.
* [The second result](RHClearing.lean#L92) reads the prime property from \(x\). For two certified points, [equality of the sets](RHStrata.lean#L76) is equivalent to association of their denominators. Different numerators and different points can give the same set.
* [Every immediate image occurs](RHStrata.lean#L55) as \(D_x\) for a ball point with \(qx=e\) and prime \(q\). This supplies a representative without assuming a prior presentation of the image. It does not certify every point in the ambient plane.
* [The contact theorem](RHNative.lean#L122) takes the datum alone and produces a frame, moves and a point passing the test. Its statement uses contact and reachability alone. The proof uses the recovered arithmetic.

For the point with denominator \(1+i\) above, the test gives \((1+i)S\) with no intervening paired image. In contrast, multiplying by \(1+i\) again gives a strictly smaller image. This explains how to read a factorization as a chain of inclusions without choosing representatives of a quotient.

### Eliminating the input certificate

One [nonzero clearing mark suffices](RHReduce.lean#L70) for a ball point. The two numerator coordinates and the denominator have a common generator, obtained by applying the two-input construction twice. Cancelling it gives a triple that generates the unit. The [construction](RHReduce.lean#L21) transfers both coordinate readings to the same point after cancellation.

Consequently a ball point has a reduced presentation [exactly when](RHReduce.lean#L84) it has a nonzero clearing mark. For **any** ball point \(x\), [the stronger equivalence](RHReduce.lean#L95) is

\[
 D_x\text{ is an immediate image}\quad\Longleftrightarrow\quad
 \exists p,q,\ \operatorname{Node}(x,p,q)\ \land\ q\text{ satisfies the prime equation}.
\]

No prior rationality or denominator hypothesis occurs in this equivalence. It does not say that every ball point is rational.

## What four comparisons determine

Take one immediate step from the image of a nonzero walk mark \(q\) to the image of \(s\). The [step theorem](RHEdge.lean#L101) produces a prime \(p\) with \(s=pq\). Write \(x=1/q\), \(y=1/s\), and \(N(p)=pp^*\). The child point \(y\) is in the open ball. If the parent mark is a unit, \(x\) is on its boundary. We only need the compact diagonal there.

Read four entries on the two selected tables,

\[
 C=K(x,x), \qquad D=K(y,y), \qquad k=K(x,y),\qquad l=L(x,y).
\]

The [reading rule](RHRead.lean#L96) allows any realization of the specified entries. For a compact diagonal recover a self-pairing \(h\). For the common mixed entries recover a pairing \(a\). A candidate \(u\) passes when \(au=h\). This rule uses the pairing and multiplication already recovered from the datum. It never asks for a prime, a factorization, a conjugate or a norm.

| Entries used | Unique output | Action on the child mark \(s\) |
|---|---|---|
| \(C,k,l\) | \(p^*\) | \(p^*s=N(p)q\), one further prime step |
| \(D,k,l\) | \(p^{-1}\) | \(p^{-1}s=q\), back to the parent |
| Both triples | \(b\) such that \(b p^{-1}=p^*\) | The scale \(b=N(p)>1\) |

The [two ratios](RHRead.lean#L160) and the [scale](RHEdge.lean#L62) are literal equalities on the recovered scalar axis. Replacing either mark by another with the same image preserves the [scale](RHWeight.lean#L29). The individual multipliers can depend on the marks.

There is a genuine ambiguity to check before dividing. The two cubic readings permit a second candidate \(a'\) only if \(a+a'=0\) and \(aa'=3\). [Inside the ball](RHRead.lean#L22), both squared norms are strictly below one. Their product cannot be nine. [For inverse marks](RHRead.lean#L50), \(a^{-1}=qs^*\) is a lattice element. The exceptional alternative would make \(a'=3qs^*\) and \(a=-a'\) lattice elements and force three to be a unit. This second argument even allows the competing realization to lie outside the ball. It handles the edge from the unit without evaluating \(L(x,x)\) there.

### The quarter-turn inside the first prime

For either orientation take \(p=1+i\). [Positive normalization](RHDirection.lean#L27) uniquely separates a nonzero scalar into a positive magnitude \(a\) and a direction \(c\) acting centrally on both tables. The [first prime calculation](RHDirection.lean#L64) gives

\[
 a^2=2,\qquad ac=1+i,\qquad c^2=i,\qquad c\notin S.
\]

Thus two steps of the normalized direction reproduce the chosen quarter-turn. The positive magnitude is constructed as the norm of a square root supplied by the geometry. The proof requires no preferred square root or analytic angle. For any prime the [normalized scalar returns](RHReadback.lean#L20) agree, \(p^*/a=a/p=c^*\). Conjugation preserves [prime multiplicities](RHPrimeStar.lean#L53) when applied to both the prime and the mark, and preserves [total depth](RHPrimeStar.lean#L69).

[The theorem from the datum](RHNative.lean#L171) records these results together for one frame and its tables. The [general statement](RHNative.lean#L25) includes them for each admissible frame move, root motion and choice of orientation.

## Reading arbitrary pairs and recovering the datum

The four readings above were chosen for a prime step. There is a different set of four that works for every pair \(x,y\) in the plane. Form the sum \(u=x+x\) with the recovered addition and read

\[
     K(x,y),\quad L(x,y),\quad K(u,y),\quad L(u,y).
\]

Allow any names realizing these four entries. The [global reading theorem](RHProbe.lean#L65) gives a unique possible scalar pairing. The proof reuses the signed geometry theorem `hs_match_twice`. If two different pairings survived the first comparison, their product would equal three. Doubling the first inputs multiplies that product by four. It cannot equal three again. No lattice, open ball, prime or choice of a cube root enters this proof.

[The converse](RHReenter.lean#L55) starts from a shorter record than the full arithmetic and geometry report. It asks for two facts simultaneously.

1. One face induces the input contacts. It has a constant row naming the unit and a successful reconstruction at that row's diagonal.
2. At every name of the origin the four entries give a unique scalar reading for every pair.

The first fact supplies the marked geometry. For the second, compare an axis point \(x\) with the unit. A second name for the same row would be another valid scalar reading of precisely those observations. [Uniqueness of the reading](RHReenter.lean#L41) forces those names to agree. The separation proof uses the reading law alone. In particular, it does not use the reconstructed entry.

[The equivalence](RHReenter.lean#L89) holds for the original relation \(Q\). The reconstruction test `hs_rebuild` still includes a marked frame. The converse recovers the datum for \(Q\). It does not certify that all other entries of arbitrarily supplied tables equal the selected tables. The dependency audit separates the reverse proof from construction of the selected solution and from the forward proof of the reading law.

## Recovering distance from projective measurements

The [metric result from the datum](RHMetricLaws.lean#L66) works on the same two tables. Let \(h\) denote the recovered Hermitian pairing. For two points \(p,q\), put
\[
 d=h(p-q,p-q),\qquad B=h(p,p)h(q,q)-h(p,q)h(q,p).
\]
On each face use [three readings](RHRadialGram.lean#L20). Divide the quadrance between the points by the product of their two spreads to the origin. Lean expresses this as a multiplication equation. The [result](RHMeasuredMinor.lean#L41) is \(B+d\) on the compact face and \(B-d\) on the partner face wherever that reading exists. The two values determine \(d\) and \(B\) by [difference and sum](RHDualRead.lean#L26). When \(h(p,p)h(q,q)\ne0\), the ordinary [spread](RHDualRead.lean#L62) is \(B/(h(p,p)h(q,q))\).

On the [scalar axis](RHMeasuredMinor.lean#L83) the Gram determinant vanishes. The compact measurement alone gives \(N(p-q)\). Taking [one endpoint at the origin](RHMeasuredMinor.lean#L92) gives \(h(p,p)\) on the entire plane. These [readings persist](RHMetricReturn.lean#L19) under a second solution on those same tables.

The diagonal also gives the sum \(h(p,q)+h(q,p)\) by subtracting \(d\) from \(h(p,p)+h(q,q)\). Repeat with the first input turned by the recovered quarter-turn, using that same turn on the candidate scalar. Together the [two comparisons](RHPolarize.lean#L21) [determine the pairing](RHPolarize.lean#L26), hence the graphs of [conjugation](RHPolarize.lean#L62) and [scalar action](RHPolarize.lean#L69). This reconstruction uses the recovered frame, its operations and the projective reading rule. It does not construct a field from an unstructured list of distances.

## Reading a real ratio from the tables

The [mirror theorem from the datum](RHMirrorLaws.lean#L63) constructs a test on a single recovered frame. It applies to every pair of scalars \(x,c\) with \(c\ne 0\). Compare the actual labels on both faces at
\[
 (x,c)\ \text{and}\ (c,x),\qquad
 (x+x,c)\ \text{and}\ (c+c,x).
\]
The [observable](RHTranspose.lean#L21) uses only the tables and addition. On the whole plane, [agreement](RHTranspose.lean#L38) is equivalent to self-adjointness of \(h(x,c)\). The second comparison resolves a possible cubic ambiguity. On the axis, if \(x=ca\) then \(h(x,c)=N(c)a\), so the [same observations](RHTranspose.lean#L60) say exactly that \(a=a^*\).

There is an independent geometric reading. Form the two opposite quarter-turns \(p=ci,\ q=ci^*\). The [compact distance test](RHMirrorDistance.lean#L17) asks for a common measured value at \((x,p)\) and \((x,q)\). The [unit calculation](RHMirrorDistance.lean#L22) and [rescaling proof](RHMirrorDistance.lean#L86) give
\[
 N(x-p)=N(x-q)\quad\Longleftrightarrow\quad a=a^*.
\]
Switching the orientation interchanges the probes. The [joint result](RHMirrorLaws.lean#L33) constructs both a passing input \(c\) and a failing input \(ci\) for the same reference. It supplies the quotient and proves uniqueness. No premise requires the observations to agree.

## Recovering the frame from the tables

There is a [second equivalence](RHAxis.lean#L99) that dispenses with the reconstructed entry. Fix the two tables, the contact relation \(Q\), the unit \(e\) and a candidate origin \(o\). One face must induce \(Q\). The [test](RHAxis.lean#L21) asks for the four-reading law at \(o\) together with the following conditions.

- Each point on the unit axis is \(o\) or is reached from \(e\) by two applications of the same motion in a paired action. The action may depend on the target.
- Some motion paired with itself takes \(e\) to a point in contact with \(e\). Every motion paired with itself preserves both sets of output labels exactly.
- A shift sends \(o\) to \(e\). It must be onto, be defined everywhere, and preserve the indicated comparisons along each nonblank axis. Its steps must meet the geometric alternatives in `rw_step`. A shifted point either meets the unit axis or its source contacts the unit. In the latter alternative the source must be aligned with the unit or be movable onto that axis by a contact symmetry while the shifted point meets the transverse axis.
- The transverse mark has no contact with the unit axis. An everywhere-defined, onto motion takes it to \(e\) while preserving every label of both tables.

Here is why the label test works. For a motion \(D\) carrying \(x,y\) to \(u,v\), [literal label preservation](RHLabels.lean#L24) preserves contacts, so it also carries any intrinsic double of \(y\) to an intrinsic double of \(v\). The observations at \((y,x)\) and at its double therefore reappear at \((v,u)\) and its double. Unique decoding identifies the scalar. [Evaluating the scalar](RHLabels.lean#L38) at the image of the unit under any paired motion gives the same contact answer on both pairs. The [full comparison law](RHLabels.lean#L49) follows. Conversely, [on the selected tables](RHLabels.lean#L76) that law preserves all the original labels.

[The frame proof](RHAxis.lean#L31) combines this comparison law with axis separation and the two-step condition. It derives the isolated contact for each nonorigin axis point, the equality required at the exceptional shift, and the comparison rows. [The return to the datum](RHAxis.lean#L65) uses neither the table selection theorem nor the old reconstructed entry. [The two turns](RHAxis.lean#L107) are then obtained at the **same** \(e,o\). Every motion realizing such a turn preserves the given tables. The choice of which direction to call \(i\) is left open. These results recover the datum and its motions. They do not identify arbitrary tables passing the tests with the two cubic formulas.

### The six conditions and the cubic

The [six conditions](RHHeight.lean#L22) operate together on the compact table. They require a probe frame, separation on the marked axis, exclusion of the contact box, the path equation with the table's own unit reading, a realization of the unit reading at an allowed height and exclusion of every narrower realization. They form one equivalence with exact return. They are not six independent proofs of the same implication.

[Starting with the contact datum](RHHeight.lean#L121), transport both tables and the unit to the occupied rows. [On the compact contacts](RHHeight.lean#L81) the joint test reconstructs the whole compact table. Applying the reconstruction again leaves the entries unchanged. Any other table satisfying all six tests with the same contacts agrees entry by entry, and its canonical partner agrees with the original partner. The full solution supplies the relation between the two faces.

The [power comparison](RHHeight.lean#L40) identifies the geometric sum with the recovered sum. Among the indexed positive powers in that construction, exact return and the six tests each select precisely \((e+e)+e\). The terminal count in the modular proof gives the same point. This compares powers in the stated construction and makes no classification claim about arbitrary functions with a chosen symmetry group.

The [exchange example](RHExchange.lean#L182) shows why the full condition matters. Conjugate only the partner outputs of a constructed solution. The contacts, the zero and unit readings, and the recorded axis test survive. A nonreal reading changes, and the altered pair fails full selection in either order.

### How far the readings go on their own

Take three names \(o,e,f\) with contacts only at \((e,e),(e,f),(f,e)\). The two tables have the following values. An ordered pair in a cell gives the first and second output.

| Input | \(o\) | \(e\) | \(f\) |
|---|---|---|---|
| \(o\) | \(e,e\) | \(e,e\) | \(e,e\) |
| \(e\) | \(e,e\) | \(e,o\) | \(o,o\) |
| \(f\) | \(e,e\) | \(o,o\) | \(o,e\) |

Both tables have the same constant row and unit. The marked diagonal has opposite contact status on the two faces. The second output alone identifies contact. The rows are nested, so their union gives [an admissible intrinsic sum](RHSmall.lean#L109) in which each name is its own double. The [four readings](RHSmall.lean#L188) uniquely identify the scalar. Even the [general recording and readback rule](RHSmallRecord.lean#L58) holds for every proposition, and [the weakened conditions are recorded](RHSmallRecord.lean#L71). Yet [every line motion](RHSmall.lean#L77) fixes all three names, which excludes the required interchange and hence the datum. This example tests the weakened conditions only. Neither table is being proposed as a selected compact-dual kernel.

## What is recorded

[Readback](RHNative.lean#L54) quantifies over every starting proposition \(Z\) and each finite history of observations, replies and recordings. At the endpoint, membership of the resulting record is equivalent to \(Z\), and the current tables carry their own regenerated arithmetic. The [constructed model](RHNative.lean#L89) also retains the original readback rule, has a first full reply and admits further replies.

The converse reads the shared geometry to recover the datum. Arithmetic alone has not been shown sufficient for this converse. A conditional theorem is recorded with all its hypotheses. Checking a record does not produce a proof of every proposition or eliminate the type theory of the checking kernel. Nor does this development imply an analytic zero theorem.

### One model for the theorem inventory

The [common model](RHBook.lean#L169) chooses a carrier, contact relation, unit and two tables before quantifying over the statements to record. Inside [the recording rule](RHBook.lean#L57), the motions, origin, quarter-turn and geometric presentation are fixed before any family of propositions is supplied. A full reply exists. At each finite endpoint the two tables record the original statements, their specializations to the starting frame and their specializations to the endpoint. They also record the datum, the geometry, the arithmetic and the further reading rule.

[The geometric presentation](RHChart.lean#L27) is built from the compact face of this very model. Flags are point labels carrying the paired geometric information. Forgetting that information reaches every point of the original space, sends the marked unit to the unit and transports the compact table in both inputs and the output. This is why the old geometry hypotheses `Spine` and `ReciprocalPanel` can be used together. [The application theorem](RHBook.lean#L72) supplies them for the flag space, alongside the original contact frame. It never equates the two carrier types.

For a [general input](RHBook.lean#L128) the recording is on occupied rows. The correspondence carries both original tables. [One record suffices for recovery](RHBook.lean#L152) given this correspondence, row separation and the displayed condition on names on the original axis. No theorem here asserts that every presentation of an arbitrary input admits a productive reply on its original names.

[Recovery from the recorded statements](RECOVERY.md) now covers the joint proof, reconstruction of the frame applications from a single input, and repeated recording on the same tables. The [projection index](verification/native/projections.tsv) gives the path to each theorem. The audit kernel checks thirteen additional terms, including the projected construction and reading rules. These temporary terms are outside the list of source declarations. The driver also checks that the translation body contains no direct theorem constants.

### Which premises were supplied?

[The application register](verification/native/applications.tsv) has one row per original theorem. Positions count the original outer binders from one. For example, the model fixes the carrier and relation of [the quarter-turn theorem](RHMotion.lean#L155), then supplies its third argument, the datum. All three inputs have been filled. In [the step theorem](RHEdge.lean#L101) it supplies the marked frame, separation, orientation, both table formulas and the [identification of the walk with the Gaussian lattice](RHBookReturn.lean#L15). The last fact follows from the supplied motions. The two marks, membership of the first mark and the cover step remain inputs to that specialization. The universal theorem still quantifies over them.

In the independent replay, the model supplies 6,177 outer proposition arguments in 4,434 applications, including all 44 direct datum premises. Of those applications, 939 have no outer proposition inputs left and 536 have no outer inputs of any kind left. The inventory contains 15,176 unmatched outer proposition arguments after this pass, including those of unchanged theorems. These are repeated binder occurrences. A theorem may require, for example, that a candidate point lie in the open ball. Its statement still applies only to such points. The matching procedure does not search for every possible way of applying a theorem.

The [compact presentation theorem](RHRefold.lean#L23) supplies 511 of these outer arguments across 480 applications. Among them are all 138 occurrences of commutativity in the form `Abelian`, 60 of 62 occurrences of `Start` and 62 of 65 occurrences of `OrbitSource`. The five exceptions are [accounted for in separate applications](RECOVERY.md#how-the-earlier-source-conditions-enter). The generic matcher can leave an argument unmatched because it has already chosen the original carrier for another argument. This is different from needing a new assumption.

### The four datum applications with additional inputs

The generic register matches the literal datum wherever it is a leading hypothesis. In four cases this leaves a further choice of inputs. [The simultaneous proof](RHFeedback.lean#L48) instantiates those four results on \(R=\operatorname{Links}(K)\). It constructs a common frame for the compact contacts. All four conclusions occur together in [one record](RHFeedback.lean#L33).

| General theorem | What the compact realization supplies | Conclusion |
|---|---|---|
| `ls_grid_of` | The frame's comparison motion, with its contact and row laws | Every nonorigin point on the marked axis is reached in two compatible steps |
| `ls_repeat_of_datum` | A recovered quarter-turn \(H\) with \(H(e)=i\) and its paired motion | For each nonzero axis mark \(b\) there is a paired action sending \(e\) to \(b\) and \(i\) to an image of \(b\) under \(H\) |
| `pure_back_flip` | The compact geometry and its marked frame | The flipped contacts satisfy the datum and agree pointwise with the contacts read from \(L\) |
| `pure_back_transport` | The projection from the flag presentation and [its distinguished axis](RHFeedback.lean#L22) | A frame on the flag space with the return law for every motion paired with itself |

This is an existence result for those choices of motions and presentations. The general theorems retain their hypotheses. In particular the two-step action reaching an arbitrary axis point may depend on that point. The quarter-turn is associated with reaching the opposite of the unit.

## Verification

The independent branch has 301 modules including the historical loader, with 1,394 new theorems and 280 new definitions. The replay checks all 6,444 signed modular declarations, 496 additional historical declarations and 1,674 new named declarations plus three generated pattern matchers. It checks 6,688 theorem recordings and separately replays 185 profiles. The modular inventory includes 20 theorems outside the transitive dependencies of this branch. They are checked for completeness without adding them as premises to the forward proof.

The [historical inventory](audit/height.names) identifies the exact dependencies of `joint_height_iff`, `power_return_iff` and `joint_height_recovery` missing from the signed checkpoint. It includes 375 theorems. The [optional extraction script](audit/extract_height.py) reads the earlier incidence height build. Normal verification uses the included, hash-checked [proof data](audit/height.gz). The [loader](RHHeightData.lean) checks the names and replays the declarations. The separate empty-kernel audit checks those same terms with the rest of the proof. The loader and extraction programs stay outside the theorem inventory.

The audit checks the direct dependencies of the motion, walk, image and point tests. It checks the statement of the contact theorem separately from its proof. Inserting a supplied denominator, a prime criterion into the image test or arithmetic into the contact statement causes rejection. It checks the proposition binders of the existence, frame, selection and counterexample proofs. The full replay starts with an empty environment at trust level zero, checks for axiom declarations and requires rejection of a corrupted example proof.

The [dependency report](verification/native/profiles.tsv) gives a useful comparison of the two reverse proofs. The earlier reconstructed-entry route uses 2,338 declarations, including 1,814 theorems. The motion and label route uses 114 declarations, including 48 theorems. This counts everything required to prove the respective implications. The hypotheses differ. The separate proof that the datum provides the motions and labels is included in the forward audit.

The audit checks that the [axis test](RHAxis.lean#L21) has no hidden frame, row separation, comparison equality, turn or datum. It checks that [separation](RHReenter.lean#L41) uses the reading law alone and that [recovery](RHAxis.lean#L65) constructs the comparison frame without the earlier reconstruction or the forward selection theorem. The turn proof must use the frame just recovered. The small example must establish recording independently of the selected solution.

The audit restricts the cell rule to the two tables, the recovered pairing, multiplication and logical connectives. It checks that the ball calculation has no lattice dependency, that the inverse-mark argument is independent of the ball reading theorem and the prime criterion, and that positive normalization constructs its root.

The audit checks that the universal theorems on numbers, orientation, prime factorization, depth, cell readings, contact multiplication and the full return use no Lean `Nat` declarations. It also checks that the count walk is independent of signed counts and that both smaller walks are independent of the Gaussian lattice. The audit also checks that the proof of factorization existence uses bounded search and descent independently of uniqueness. Neither the definition by prime steps nor the definition by repeated removal refers to the other. The separate, unconditional model uses Lean's inductive natural numbers. The combined ledger includes that model and the full signed base. These facts concern proof dependencies. Lean's kernel and its underlying type theory still provide the rules of proof.

Run these commands in the package directory with Python 3.11 or later. The inventory and Python tests use saved evidence. Both replay commands use one guarded Lean worker and the pinned Lean 4.29.1 Apple silicon executable. Set `MODULAR_LEAN` to the executable path if necessary.

```sh
python3 -B verify.py --native --inventory
python3 -B verify.py --native --book
python3 -B test_native.py
python3 -B verify.py --native --fresh
```

The `--book` command replays the union, builds and reads back the joint record and checks the rejection controls. It leaves the saved inventory alone. The full check additionally builds the individual records and replays each profile. To regenerate the saved evidence, `--native --replay` reruns the kernel audit with the compiled module cache. It checks source, dependency and output hashes before reusing a module. `--native --refresh` also rebuilds every module.

The portable copy includes `base.zip`. The source checkout can instead read the matching Git objects. Both forms check the signed base file manifest before building. The guard sets a 9,536 MiB ceiling, disables asynchronous elaboration and checks for other proof workers. Builds stay under `.build/`.

[The source inventory](verification/native/inventory.tsv) lists the new declarations. [The recording index](verification/native/recordings.tsv) lists every checked theorem, including the signed base and historical height proofs. [The profiles](verification/native/profiles.tsv) separate the full modular replay, the individual results, the general theorem and the example. [The ledger](verification/native/kernel.json.gz) preserves statements, binder analyses and dependencies. [The totals](verification/native/totals.json) pin the ledger and sources.
