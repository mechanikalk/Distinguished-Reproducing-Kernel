# P-256 in quadratic projective coordinates

The elliptic law transports exactly onto the image of an injective encoding. For the concrete encoding below, the **only** scalar represented by an invertible two-by-two matrix over \(\mathbb Q_3\) is the identity modulo the group order. Allowing a different injective encoding adds exactly one possibility, negation.

The main Lean declarations are in [PrimeTransport.lean](PrimeTransport.lean) and [PrimeTransportClassification.lean](PrimeTransportClassification.lean), in the namespace `CompactDualSpectrum.Transport`. The proofs use the P-256 parameters of [NIST SP 800-186, §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). Here \(p\) is the field modulus and \(n\) is the order of the base point \(G\).

## What is being transported?

In the earlier quadratic chart a parameter \(a+b\delta\), with \(\delta^2=-3\), determines a direction \([a:b]\). The earlier parametrization concerned operators on torsion. It supplied no canonical map from the rational points of P-256 to those directions. We choose and verify a separate embedding of points into the same coordinate space. No Frobenius orbit quotient is taken.

Write \(\bar x,\bar y\) for the least nonnegative representatives of the two field elements. Set
\[
D(O)=[1:0], \qquad D(x,y)=[\bar x+p\bar y:1].
\]
All pairs above have a component equal to one. They separate points both over \(\mathbb Q_3\) and modulo \(3^{324}\), since \(0\le \bar x+p\bar y<p^2<3^{324}\). This is a lossless encoding of both coordinates. It does not shorten the representation.

On canonical representatives of the image define
\[
D(P)\boxplus D(Q)=D(P+Q),\qquad [k]_{\boxplus}D(P)=D([k]P).
\]
The image is an abelian group, with identity \(D(O)\). [PrimeTransportLaw](PrimeTransportLaw.lean) constructs the group and additive equivalence for any injection. [PrimeTransportProjective](PrimeTransportProjective.lean) and [PrimeTransportDigits](PrimeTransportDigits.lean) instantiate this construction on the actual curve. An arbitrary change of projective representative by a unit preserves point separation.

[PrimeTransportFormula](PrimeTransportFormula.lean) implements the law directly on the canonical finite representatives. For \([z:1]\), use the least nonnegative representative of \(z\), recover \(x\) by its remainder modulo \(p\) and \(y\) by its quotient, and return the other input when one summand is infinity. For inverse points return infinity. Otherwise the field slope is
\[
s=\begin{cases}
(v-y)/(u-x)&x\ne u,\\
3(x^2-1)/(2y)&(x,y)=(u,v).
\end{cases}
\]
The output is \(D(x',y')\), where \(x'=s^2-x-u\) and \(y'=s(x-x')-y\). The theorem `digitAdd_is_law` proves agreement with the transported group operation on every encoded input. The formula makes no assertion about malformed inputs.

## Which matrices are possible?

For any encoding by directions \(v(P)\), the test is whether there exists one matrix \(M\) for the entire map \(f\) such that
\[
 v(f(P))=u_P Mv(P)
\]
for every \(P\). The scale \(u_P\) may vary at every step and is a unit. A quadratic multiplier \(a+b\delta\) has matrix \(\left(\begin{smallmatrix}a&-3b\\ b&a\end{smallmatrix}\right)\), so the matrix test includes all such multipliers.

| Coefficients and encoding | Proven conclusion | Lean declaration |
|---|---|---|
| \(\mathbb Q_3\), the packed \(D\) | An invertible matrix realizes \([k]\) exactly for \(k\equiv1\pmod n\) | `packed_projective_iff` |
| \(\mathbb Q_3\), some injective encoding | An invertible matrix realizes \([k]\) exactly for \(k\equiv\pm1\pmod n\) | `projective_scalar_iff` |
| \(\mathbb Q_3\), any injective encoding | Doubling and every nonzero translation are impossible even with a singular matrix | `doubling_obstruction`, `translation_obstruction` |
| \(\mathbb Z/3^s\mathbb Z\) for every \(s\ge1\), or \(\mathbb F_p\), any injective encoding | No invertible matrix realizes doubling or a nonzero translation | `doubling_obstruction`, `translation_obstruction` |

Scalar classifications quantify over natural \(k\), which represent all residues modulo \(n\). The transported law itself preserves all integer multiples. At finite precision the code uses \(s=r+1\). The nonexistence proofs allow the encoding to change with the precision.

## Proof outline

1. **The public curve and its order.** [PrimeTraceP256](PrimeTraceP256.lean) and [PrimeTransportOrder](PrimeTransportOrder.lean) certify primality of \(p\) and \(n\). [PrimeTransportGenerator](PrimeTransportGenerator.lean) checks a fixed certificate for \([n-1]G=-G\) using 255 tangents and 165 chords in Mathlib's point group. Thus \(G\ne O\) has exact order \(n\). [PrimeTransportCard](PrimeTransportCard.lean) bounds the number of points by \(2p+1<3n\). The order is a multiple of \(n\), and [the cubic has no field root](PrimeP256NoRoot.lean), so there is no point of order two. Cauchy's theorem excludes \(2n\), proving that the group has order \(n\) and \(G\) generates it. Neither fact remains a hypothesis.
2. **Fixed points over the 3-adics.** Scalar multiplication fixes \(O\). Sending its direction to infinity puts a projectivity into affine form \(z\mapsto az+b\) on the remaining directions. On a finite invariant set it permutes the points. If a point is periodic and moves, its nonzero first difference forces \(a\) to have finite order. [PrimeTransportAdic](PrimeTransportAdic.lean) proves \(a^2=1\) and the affine orbit has period dividing two. [PrimeTransportMobius](PrimeTransportMobius.lean) and [PrimeTransportRepeat](PrimeTransportRepeat.lean) justify the coordinate change and finiteness step. It follows that \([k^2]G=G\), hence \(k=\pm1\bmod n\). The independent [tangent witness](PrimeTransportWitness.lean) checks \(4G\ne G\) directly, so the doubling obstruction over \(\mathbb Q_3\) works even without the order calculation.
3. **Why the two encodings differ.** [PrimeTransportSigns](PrimeTransportSigns.lean) assigns distinct integer labels to opposite pairs and opposite signs to the two members, with zero at the identity. Then \(z\mapsto-z\) realizes negation. This construction uses a choice of labels. For the explicit packed encoding, a matrix swapping all opposite pairs would require one constant sum \(z(P)+z(-P)\). [PrimeTransportRigid](PrimeTransportRigid.lean) computes that sum as \(2\bar x+p^2\) and checks two different values.
4. **Translation over the 3-adics.** A translation by a nonzero point has no fixed point. [PrimeTransportTranslate](PrimeTransportTranslate.lean) uses the determinants \(d_j=\det(M^j v,v)\) and their recurrence \(d_{j+2}=T d_{j+1}-D d_j\), with \(T\) the trace and \(D\) the determinant of \(M\). For an invertible matrix moving the direction, [PrimeTransportRecurrence](PrimeTransportRecurrence.lean) proves \(d_{48m+1}\ne0\) by normalizing the odd subsequence and reducing modulo three. But \(n\equiv1\bmod48\) and the translation returns after \(n\) steps. A singular matrix would force a constant map.
5. **Finite rings and the Solinas field.** [PrimeTransportExponent](PrimeTransportExponent.lean) gives the common matrix exponent \(48\cdot3^{s-1}\) modulo \(3^s\). [PrimeTransportPeriods](PrimeTransportPeriods.lean) and [PrimeTransportSolinas](PrimeTransportSolinas.lean) intersect the matrix periods with the scalar period bound \(n-1\), leaving a divisor of 48 in both settings. Doubling would require \(2^{48}\equiv1\bmod n\), which fails. A nonzero translation would need period \(n\), coprime to the respective bounds.

These statements concern one fixed matrix per map in two homogeneous coordinates. They give no lower bound for general algorithms, higher-dimensional models, or nonlinear updates.

## Reproduce the verification

Unpack the project and run the following from its root with Lean and Mathlib v4.29.1.

~~~sh
lake exe cache get
lake build
~~~

The archive contains all project modules in the import closure, the dependency manifest, and the build log. The first build needs Mathlib and its dependencies. Warnings are errors. The archive also includes SHA-256 checksums for the supplied files. All reported axiom dependencies belong to `propext`, `Classical.choice`, and `Quot.sound`. No new axioms or proof placeholders are used.
