# What the two defects measure

At each prime norm \(n\), keep the first nonzero coefficient \(A\) and let \(B\) be the coefficient at the same order after deleting that prime on one side. Write \(p\) for the prime point, \(N(p)=n\), and \(m=p(A-B)/A\). Work first on the scalar axis recovered from the contact datum. Take \(A\ne0\), \(p\ne0\), \(B\ne A\). The symbol \(z^*\) denotes the recovered adjoint.

**One original contact determines the partner of \(B\).** Among the aligned coefficients \(C\) there is a unique one for which the two actions, by \(m\) on the row and by \(p(A-C)/A\) on the column, preserve even one original contact. Call it \(B^\sharp\). It preserves every comparison in this pairing, and reflecting twice gives \(B\). The [reflection theorem](RHContactFixed.lean#L35) proves all this from the original relation.

The question about the zero is whether **the coefficient itself is this partner**. At the two selected primes we can ask this in a single incidence test.

## One pair of points, three images

Use \(p_2=1+i\), \(p_5=2+i\), and \(p_{10}=p_2p_5\). Each deletion acts on the entire plane. Let their actions be \(D_2,D_5,D_{10}\). The [intersection calculation](TEN.md#read-the-three-multipliers-from-the-deletions) supplies \(D_{10}=D_2D_5=D_5D_2\) from the two singles. It uses the multiples of 10.

The [joint theorem](RHContactLaws.lean#L45) equates three statements.

1. There are points \(x,y\) such that all three pairs \((D_n x,D_n y)\) are in contact, for \(n=2,5,10\).
2. \(B_2=B_2^\sharp\) and \(B_5=B_5^\sharp\).
3. The three reciprocal readings share one compact label in the unit column.

The [first statement](RHContactProduct.lean#L74) uses only a relation and three graphs. It does not require \(Q(x,y)\). To see why it works, suppose the first statement holds. The second image is a contact that \(D_2\) sends to the third. The first image is a contact that \(D_5\) sends to the third. Thus each motion preserves one contact. As shown below, each then preserves and reflects every contact, so even \(Q(x,y)\) follows. Conversely, take [an existing contact](RHContactScale.lean#L26) and apply the two simultaneous symmetries and their product. This proves the [incidence test](RHContactProduct.lean#L85) for independent multipliers. The [cubic argument](RHReadProducts.lean#L83) gives the link with the third statement.

## Why one contact suffices

Write \(h(x,y)\) for the recovered pairing. All contacts have one common nonzero pairing value. In ordinary coordinates this is \(-1\). Lean uses uniqueness on the marked axis and the blank row at the origin. Moving the first point by \(a\) and the second by \(b\) gives
\[
 h(ax,by)=a b^* h(x,y).
\]
If both the original pair and the image are contacts we can cancel the common value. Thus \(ab^*=1\). Conversely this equality preserves the pairing everywhere, including outside the scalar axis. The [cancellation](RHContactScale.lean#L50) and [table proofs](RHContactScale.lean#L79) give equivalence for each output name separately on both faces.

The datum's final clause gives return for simultaneous motions, formally \( \forall D,\ \mathrm{pair}(D,D)\Rightarrow\mathrm{returns}(e,D)\). The [mixed condition](RHContactProduct.lean#L33) allows the column motion \(b=1/a^*\). The [simultaneous condition](RHContactProduct.lean#L59) sets \(b=a\), so \(N(a)=1\). Both are tested in the same unit.

## Reflection of the coefficient

Set \(d=(A-B)/A\), so the recovered root is \(u=1/d\). The complementary root \(v\) satisfies \(uv=n\). The [reflected multiplier](RHContactMirror.lean#L23) is \(p/v^*\), which pairs with \(p/u\) because \(pp^*=uv\). The corresponding coefficient obeys
\[
 d^\sharp=\frac{A-B^\sharp}{A}=\frac{1}{n d^*},\qquad
 B^\sharp=A-\frac{AA^*}{n(A-B)^*}.
\]
The proof defines [reflection by contact](RHContactMirror.lean#L67) and recovers this rule through multiplication and addition. It proves uniqueness even against the candidate \(C=A\). In particular \(B=B^\sharp\) precisely when \(v=u^*\).

For example at \(A=1,\ p=1+i\), the coefficient \(B=0\) has partner \(1/2\). Their multipliers are \(1+i\) and \((1+i)/2\). They preserve all mixed comparisons. Using \(1+i\) in both slots doubles the pairing, so no contact survives. In contrast \(B=(1-i)/2\) gives the quarter-turn \(i\), and is its own partner. The [Lean examples](RHContactExamples.lean#L28) construct both behaviors for each prime and every live reference on the very same recovered plane. These witnesses range over internal coefficients. They do not assert that the coefficients occur at zeta zeros.

## What is supplied at a zeta zero

This paragraph uses ordinary complex analysis outside Lean. Put \(G(s)=\zeta(s)\zeta(1-s)\), and let \(A\) be its leading coefficient at \(\rho\). The [zeta reflection formula](https://dlmf.nist.gov/25.4.E1) and conjugation symmetry from the [Dirichlet series](https://dlmf.nist.gov/25.2.E1) give the partner point \(1-\bar\rho\) for nontrivial zeros. Deleting on the first side multiplies \(G(s)\) by \(1-n^{-s}\). Reading the coefficient at the original order gives
\[
 d_n(\rho)=n^{-\rho},\qquad
 d_n(1-\bar\rho)=\frac1{n\,\overline{d_n(\rho)}}.
\]
This works at any finite multiplicity. Each point uses its own leading coefficient to normalize the deletion. Expressing both ratios at a common reference \(A\) gives exactly the two internal formulas above. In fact the two ratios satisfy the mixed relation for every complex \(\rho\). Even simultaneous mixed transport at 2, 5 and 10 therefore places no restriction on \(\Re\rho\).

For the same motion in both slots the signed change of scale is
\[
 \Delta_n=N(m_n)-1=n^{1-2\Re\rho}-1,\qquad
 R(m_n)-2=\frac{\Delta_n^2}{1+\Delta_n}.
\]
Thus the [two reciprocal defects](TWO-FIVE.md#one-comparison-of-two-paired-defects) discard the sign. Reflection sends \(\Delta_n\) to \(-\Delta_n/(1+\Delta_n)\). If \(\Re\rho\ne 1/2\), the two signed changes have the same strict sign and \(|\Delta_5|>|\Delta_2|\). In this complex specialization, either signed change vanishes exactly on the line. Equivalently a common contact in the **two** diagonal images already forces the line, since it gives \(N(m_2)=N(m_5)\). The product image in Lean removes the need to assume a common exponent.

The [numerical check](check_coefficients.py) samples two contours, about \(\rho\) and \(1-\bar\rho\). The mixed error is the largest of \(|m_n(\rho)\overline{m_n(1-\bar\rho)}-1|\) over \(n=2,5,10\), using the product of the second contour's two multipliers for its value at 10. Here \(f\) specifies the paired base \(f(s)f(1-s)\).

| \(f\) and first contour center | Mixed error | \(\Delta_2\) | \(\Delta_5\) |
|---|---:|---:|---:|
| \(\zeta\) near \(0.5+14.134725142i\) | \(1.4\cdot10^{-15}\) | 0.000000 | 0.000000 |
| \((1-2\cdot3^{-s})\zeta(s)\) near \((\log 2+2\pi i)/\log 3\) | \(1.4\cdot10^{-15}\) or less | −0.165988 | −0.343903 |

These are double precision illustrations without certified bounds. The [modification at 3](TWO-FIVE.md#which-part-needs-a-global-argument) supplies an actual off-line zero of the modified function. It shows why these local identities and reflection alone are insufficient. It says nothing against RH for \(\zeta\).

## Proof boundary

The [trace package](RHTraceLaws.lean#L29) carries the finite theorem for either turn in the [forward result](RHReturn.lean#L127) and the [constructed model](RHReturn.lean#L136). Membership records the theorem with its original quantifiers. The existence of both kinds of coefficients rules out deriving universal simultaneous return for arbitrary coefficients from membership alone.

A proof for the actual zeros would have to show why their two diagonal images admit a common contact, or equivalently why their normalized coefficients are fixed by reflection. The formulas above express that target in ordinary complex coordinates. The formal development still needs an analytic representation of those coefficients and an independent argument forcing that contact. No hypothesis asserting it was added.
