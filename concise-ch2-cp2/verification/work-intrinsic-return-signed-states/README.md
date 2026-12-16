# Signed states, logic and the return test

[Joint theorem](ReturnSignedJoint.lean#L75) · [Return formulation](ReturnSignedJoint.lean#L90) · [Signed inverse](ReturnSignedInverse.lean#L76) · [Two examples](ReturnSignedPair.lean#L50) · [Inventory](signed-inventory.md) · [Historical supplement](swap/README.md)

## Which states are represented by points?

A comparison state is an inhabited bounded set of self-adjoint scalars containing exactly the scalars below every upper bound of the set. A point represents it when membership means being at most that point. The scalar operations and order come from the recovered incidence geometry. Throughout, two sets agree if they have the same members.

Here is the [joint criterion](ReturnSignedJoint.lean#L75) in a marked frame satisfying the existing return law and start conditions. **Every signed comparison state is represented by a point if and only if both of the following conditions hold.**

1. Every nested halving family starting at the unit interval has a common point.
2. Every nonnegative comparison state \(U\) with \(U^2=U\) is represented by a point.

Only existence occurs in the first condition. The second one [supplies uniqueness](ReturnSignedJoint.lean#L62) and weak excluded middle. The product in this second test is the previous nonnegative product. It works before additive cancellation has been established.

For a formal solution and any recovered compact frame the same conjunction is equivalent to [point representation of the upper comparisons of every bounded family](ReturnSignedJoint.lean#L90). It is also equivalent to the [earlier local test](ReturnSignedJoint.lean#L86) on one interior window. These are proved equivalences. The formal solution hypothesis alone does not force the conjunction.

### How the two conditions interact

Suppose all unit marks \(0,1,2,\ldots\) had a common upper bound. Their closure \(M\) would be a bounded state with all three properties
\[
 M+1=M,\qquad M+M=M,\qquad M^2=M.
\]
The first two statements follow from [successor closure](ReturnSignedThaw.lean#L48) and [addition of marks](ReturnSignedLive.lean#L94). The third uses [multiplication on the closed set](ReturnSignedMark.lean#L49). Such an \(M\) could not be a point, since addition by a point can always be cancelled. It also contains \(2\), distinguishing it from the unit. This rules out a common bound on marks whenever the second condition holds.

With no common bound, two distinct points cannot survive the same halving family. The [direct bisection argument](ReturnSignedDirect.lean#L49) then obtains a least upper bound for a nonempty set in the unit interval. At a midpoint \(m\), the test that every member is at most \(m\) is stable under double negation because scalar comparisons are decidable. Weak excluded middle therefore suffices to choose the next half. The unique survivor is the least upper bound. The recovered affine order reduces the general bounded case to that interval. This proof uses neither a field instance nor an enumeration of the generated scalars.

The absence of a common upper bound on marks is weaker in constructive form than supplying an explicit bounding mark for each scalar. The latter is the condition tied to the thermal threshold in the [predecessor proofs](ReturnBall.zip). A frozen state here means \(U+1=U\) for this particular comparison operation. Identifying that equation with a physical end of a thermodynamic cycle would require a separate argument.

## Signed arithmetic

In the same frame the following statements are equivalent.

* [No bounded comparison state is fixed by adding one](ReturnSignedThaw.lean#L77).
* The unit marks have no common upper bound.
* [Addition cancels](ReturnSignedThaw.lean#L107) on comparison states.
* [Every state has its reflected state as an additive inverse](ReturnSignedThaw.lean#L121).
* [Each halving family has at most one common point](ReturnSignedThaw.lean#L131).
* [Every nonnegative state containing a strictly positive scalar has a multiplicative inverse](ReturnSignedLive.lean#L127).
* [Every nonnegative idempotent is determined by its unit comparison](ReturnSignedIdem.lean#L79) in the precise sense below.

Assume these equivalent conditions for the signed product. For any comparison state \(U\), [write \(U+B=A\)](ReturnSignedSplit.lean#L53) with \(A,B\) nonnegative. It suffices to compare one member of \(U\) with zero. An [additive map on the nonnegative states](ReturnSignedLift.lean#L55) extends by \(G(U)=G(A)-G(B)\). This is [independent of the two representatives](ReturnSignedLift.lean#L78), [additive](ReturnSignedExtend.lean#L71) and [unique](ReturnSignedExtend.lean#L92). Applying the construction in both arguments gives the [signed product](ReturnSignedMaps.lean#L98).

The product [extends the nonnegative product](ReturnSignedProduct.lean#L58), [preserves and reflects scalar multiplication on represented points](ReturnSignedPoint.lean#L86), [respects agreement of states](ReturnSignedProduct.lean#L79), [commutes](ReturnSignedProduct.lean#L71), [associates](ReturnSignedRing.lean#L47), [distributes over addition](ReturnSignedProduct.lean#L84) and has the [represented unit](ReturnSignedProduct.lean#L88). Its [squares are nonnegative](ReturnSignedSquare.lean#L66) and [only zero has square zero](ReturnSignedSquare.lean#L85).

A signed state \(U\) [has a unique two-sided inverse](ReturnSignedInverse.lean#L76) exactly when \(U^2\) contains a strictly positive scalar. The construction is \(U(U^2)^{-1}\). Assuming the explicit bound by marks, [inverting from mere inequality to zero](ReturnSignedCost.lean#L51) is equivalent to eliminating double negation on existence for increasing sequences of stable propositions. This proof does not postulate that search principle.

## Logical operations as comparison states

For a proposition \(P\), let \(b(P)\) be the [closure](ReturnSignedBit.lean#L48) of zero together with one whenever \(P\) holds. Logic at this stage uses Lean propositions to specify sets. It does not presuppose a choice of truth value for every proposition.

Even without excluding frozen states, the nonnegative comparison operations satisfy

\[
\begin{aligned}
 b(P)^2 &= b(P),\\
 b(P\land Q)&=b(P)b(Q),\\
 b(P)+b(\neg P)&=1,\\
 b(P)b(Q)+b(P\lor Q)&=b(P)+b(Q).
\end{aligned}
\]

The [conjunction](ReturnSignedBit.lean#L89) is a product. The [complement](ReturnSignedGates.lean#L91) and [disjunction](ReturnSignedOr.lean#L66) are the unique solutions of the displayed sum equations, even without general cancellation. Under the equivalent conditions for cancellation, the [signed idempotents](ReturnSignedIdem.lean#L85) are precisely these states. For \(U^2=U\) the representing proposition is \(U(1)\), and \(U=b(U(1))\).

The [unit test](ReturnSignedBit.lean#L58) gives exactly \(b(P)(1)\leftrightarrow\neg\neg P\). Thus a [stable proposition](ReturnSignedOr.lean#L77) is recovered exactly. For all \(P\) at once, [unrestricted reflection](ReturnSignedOr.lean#L83) is equivalent to excluded middle \(P\lor\neg P\). [Representing every bit by a point](ReturnSignedOr.lean#L92) costs only weak excluded middle \(\neg P\lor\neg\neg P\).

The distinction affects multiplication. From \(UV=0\) and \(U\ne0\), [one can prove \(V=0\)](ReturnSignedCost.lean#L91) given cancellation. [Splitting \(UV=0\) into \(U=0\) or \(V=0\)](ReturnSignedDomain.lean#L51) is equivalent to weak excluded middle. For example the two bits for \(P\) and \(\neg P\) multiply to zero. Selecting a zero factor would separate \(\neg P\) from \(\neg\neg P\). Under bounded growing history return, [the splitting rule is equivalent to representation of every signed comparison state](ReturnSignedDomain.lean#L100).

## Tests on both previously constructed solutions

The [paired example](ReturnSignedPair.lean#L50) retains the earlier two scalar fields. They are obtained by closing \(\mathbb Q\) and \(\mathbb Q(\sqrt[3]{2})\) under nonnegative square roots and adjoining \(i\). The first plane embeds into the second preserving both tables. Both have the earlier growing histories, radial uniqueness and thermal threshold. Only the second attains the doubled unit inside the reciprocal ball.

[Each example fails the first condition](ReturnSignedGap.lean#L50) of the joint criterion. In each one the second condition is equivalent to weak excluded middle. In particular just resolving the logical issue cannot close the geometric gap. In both solutions there are two signed states omitting zero whose product is the unit and which are both unrepresented. These are the negatives of the compact factor and the reciprocal gap attached to missing comparison radii. Being able to invert a state does not guarantee an original point for it.

[Finite recording](ReturnSignedRecord.lean#L50) puts the joint criterion, the unit test, the logic equations, signed inversion and the recording equivalence itself into both tables at arbitrary finite recording depths. The statements retain their hypotheses. The construction proves no elimination rule for arbitrary unproved premises.

## Proof and dependency audit

The [inventory](signed-inventory.md) lists 123 theorems and seven definitions across 26 modules. The [input inventory](signed-inputs.md) shows the bodies and primitives used by the definitions. The [audit](signed-audit.json) gives signatures and dependency groups. Every main root has an empty axiom list.

| Group | Size | Scope |
| --- | ---: | --- |
| basis | 40 | All seven definitions, including the earlier notions on which they depend |
| plain | 36 | Signed product and bit definitions |
| readings | 1,166 | Truth tests, gates and reflection, without any no-freeze hypothesis |
| weak | 1,251 | Equivalent conditions for cancellation, fixed states and inverses |
| line | 1,264 | Signed ring, inverse and idempotent theorems |
| chain | 7,451 | Logical costs, direct bisection and the joint criterion |
| direct | 7,542 | All 129 roots except the concrete paired example |
| operators | 9,649 | Paired example, gap, joint return and recording |

The groups overlap. The first five groups have no dependence on natural numbers, Boolean values or external arithmetic operations. The larger groups can use induction on natural numbers. The direct group excludes the two concrete field-model namespaces, the tower enumeration and the previous enumeration-based completeness equivalence. In particular the argument about the entire set of upper bounds uses direct bisection.

The [main kernel log](signed-replay.log) shows 9,842 submitted declarations including 7,532 proofs and 102 further generated recursors. The fresh kernel started with zero imports at trust level zero, checked 9,944 declarations and rejected a corrupted proof. It used no Mathlib, quotient primitives, classical choice, propositional extensionality or proof placeholders. Recording checks cover all 7,532 reached proofs under the conditions stated in the log. These are checks within Lean's type theory. They do not eliminate its inference rules.

The [separate supplement](swap/README.md) concerns the original multiset dependencies. A literal equality of two permutation quotient classes for Boolean lists would imply dependent function extensionality. The three historical helper statements each imply the same principle. The supplement recomputes paths to these helpers from 442 of the original signatures. Four archived conclusions follow conditionally from the swap. The swap itself remains unproved. The supplement uses kernel quotient primitives, and historical elaboration loads the old Mathlib environment to compare the expressions. Its two replays are separate from the main construction. The [historical ledger](signed-history.json) retains 4,908 of 7,343 original entries. The 2,435 other entries remain open.

To validate the offline package, including nested predecessor archives and the supplement, run

```sh
python3 -B check_signed.py
```

To rerun the proofs with the Lean 4.29.1 toolchain and predecessor object files on the original independent workspace, run

```sh
ulimit -s 65520
python3 -B replay_signed.py
python3 -B swap/replay_swap.py
```
