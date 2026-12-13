# P-256 in the projective plane and the complex ball

**The projective completion over the original field preserves the entire group law.** There is also a simultaneous placement of the finite point set on a chosen smooth complex cubic and inside the complex hyperbolic ball. That placement preserves the identity and negation. Doubling fails both for the complex cubic group law and for every fixed complex projective transformation on these representatives.

The 70-mode experiment gives a second, executable encoding. It distinguishes all points and negation is a shift by 35. Lean rules out the requested projective scalar action for it, already at doubling.

## Three meanings of embedding

| Object | Map | What Lean establishes |
|---|---|---|
| P-256 over \(\mathbb F_p\) | \((x,y)\mapsto[x:y:1]\), \(O\mapsto[0:1:0]\) | Additive equivalence with the nonsingular projective point group, including all integer scalars |
| Chosen complex cubic | Complete Weierstrass point set in \(\mathbb{CP}^2\) | Injective map whose range is the entire cubic zero set, with a smoothness check |
| Finite P-256 point set | Signed real lift into the \(Y\ne0\) chart of the complex cubic | Injective placement inside \(\mathbb{CH}^2\), including the identity, compatible with negation |

The symbols \(p,n,b\) refer to the field modulus, group order and curve coefficient in [NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). Over the original field, [PrimeSeventyFinite.lean](PrimeSeventyFinite.lean) proves the projective equation
\[
Y^2 Z=X^3-3XZ^2+bZ^3
\]
and the equivalence with the original group. It also proves that there is no unital ring map from \(\mathbb F_p\) into \(\mathbb C\). A complex model therefore requires a choice of lift.

I chose the positive standard integer representative of \(b\) and the integer coefficient \(-3\). [PrimeSeventyCubic.lean](PrimeSeventyCubic.lean) checks the partial derivatives and smoothness of this characteristic-zero equation. [PrimeSeventyWhole.lean](PrimeSeventyWhole.lean) proves an exact description of the image of the whole complex point set in projective space, including its unique point at infinity.

## The ball chart

Use \([X:Y:Z]\) with Hermitian form \(|X|^2-|Y|^2+|Z|^2\). The negative lines have \(Y\ne0\) and give the unit ball in the coordinates \((X/Y,Z/Y)\). This is the usual [negative-line model of complex hyperbolic geometry](https://maths.dur.ac.uk/users/j.r.parker/img/CHQF.pdf#page=4) with the negative coordinate placed in the middle. The compact dual is the projective plane.

For the finite point set let \(x,y\) be the canonical residues. Define
\[
 B(x)=x^3-3x+b,\qquad
 \epsilon(y)=\begin{cases}1&y<p-y,\\-1&y\ge p-y,\end{cases}
 \qquad Y=\epsilon(y)\sqrt{B(x)} .
\]
Take \([x:Y:1]\) and send \(O\) to \([0:1:0]\). In the ball the respective images are \((x/Y,1/Y)\) and \((0,0)\). The strict inequality
\[
 |x/Y|^2+|1/Y|^2=\frac{x^2+1}{B(x)}<1
\]
holds for every nonnegative integer \(x\). The new ordinate retains the choice between opposite points. It is a real square root and generally differs from the original residue \(y\).

[PrimeSeventyBall.lean](PrimeSeventyBall.lean) proves the radius bound and injectivity. [PrimeSeventyGeometry.lean](PrimeSeventyGeometry.lean) shows that this represents exactly the selected points of the lifted cubic and that their image is a proper subset. The new complex point set has points with \(Y=0\), which are outside this chart.

For the two normalized responses
\[
 K_\pm(u,v)=\bigl(1\pm(u_1\overline v_1+u_2\overline v_2)\bigr)^{-3},
\]
changing the sign of the probe swaps the responses. On the selected real slice, the two probes \((1/2,0)\) and \((0,1/2)\) separate all points for either sign. [PrimeSeventyProbes.lean](PrimeSeventyProbes.lean) checks injectivity and nonvanishing. This uses the real slice and the fixed chart.

## Where compatibility fails

1. **Complex group doubling.** A verified P-256 point has \(x=0\). Either ordinate above zero on the complex cubic has tangent slope squared \(9/(4b)\), giving this as the abscissa of its double. That number is nonintegral. Every finite point of our lift has an integral abscissa. [PrimeSeventyTangent.lean](PrimeSeventyTangent.lean) and [PrimeSeventyLift.lean](PrimeSeventyLift.lean) formalize this counterexample with the actual Weierstrass group laws.
2. **Any fixed projective matrix on the selected image.** The identity is fixed. Projection from \([0:1:0]\) sends each finite representative to \([X:Z]=[x:1]\). A candidate matrix would induce a two-dimensional linear map acting up to scale on those directions. [PrimeSeventyDirection.lean](PrimeSeventyDirection.lean) rules this out using a prime cycle, accounting for opposite points with the same abscissa. [PrimeSeventyProjection.lean](PrimeSeventyProjection.lean) transfers that obstruction to the selected points in the plane.
3. **The entire complex curve.** A point with \(Y=0\) gives nontrivial two-torsion, so complex doubling is noninjective. It cannot be an ambient projective automorphism. Separately, [PrimeSeventyHolomorphic.lean](PrimeSeventyHolomorphic.lean) proves that every holomorphic map from a compact connected boundaryless complex manifold into the ball is constant. This is a general theorem with explicit manifold hypotheses. The project does not construct the complex manifold instance on the Weierstrass point type. The whole-cubic range and the omitted chart point are proved directly without that instance.

## Seventy homogeneous complex coordinates

For the executable test I used the signed second compact response
\[
 t(P)=\epsilon(y)(1+x+x^2)^{-3},\qquad t(O)=0,
 \quad \zeta=e^{2\pi i/70}.
\]
The underlying compact-kernel equality is in [PrimeDirectCode.lean](PrimeDirectCode.lean). The homogeneous representative is
\[
 V_k(P)=\sum_{j=0}^{69}t(P)^j \zeta^{jk},\qquad 0\le k<70.
\]
The executable function `coefficients p k j` in [PrimeSeventyCode.lean](PrimeSeventyCode.lean) returns the exact pair \((t^j,jk\bmod70)\) for each term. Its input is the empty option for \(O\), or a pair of canonical integer coordinates wrapped in an option. It assumes a valid point. Its output uses rational coefficients and integer exponents, with no hidden scalar input or numerical approximation.

[PrimeSeventyMoments.lean](PrimeSeventyMoments.lean) and [PrimeSeventyFourier.lean](PrimeSeventyFourier.lean) give two Vandermonde arguments. The output is injective in \(\mathbb{CP}^{69}\), and any 70 distinct inputs give linearly independent representatives. The identity maps to the all-ones tuple. Negation shifts the tuple by 35 places because \(\zeta^{35}=-1\).

### Why the bound of 70 was insufficient

The earlier bound came from one factor of the doubling period \(D=(n-1)/2\). The identity contributes a fixed projective line. [PrimeSeventyFixed.lean](PrimeSeventyFixed.lean) proves that for a prime \(q\mid D\) with \(\Phi_q\) irreducible over the field of the coordinates, this forces **at least \(q\) homogeneous coordinates**. The previous \(q-1\) bound did not use the fixed line.

* Taking \(q=71\) already excludes 70 coordinates.
* [PrimeSeventyPeriod.lean](PrimeSeventyPeriod.lean) certifies the much larger prime factor \(q=2624747550333869278416773953\) and the same lower bound for both \(\mathbb Q(\zeta_{4pn})\) and \(\mathbb Q(\zeta_{140pn})\). The second field includes \(i\), all the \(p\)-th and \(n\)-th roots, and all the 70th roots. The permitted complex matrix entries are unrestricted.
* [PrimeSeventy.lean](PrimeSeventy.lean) and [PrimeSeventyCode.lean](PrimeSeventyCode.lean) give the obstruction for the actual Fourier tuple. Allowing point-dependent scale, or an invertible complex change of basis of the moment vector, does not help.

The large bound concerns these coordinate fields. It is not a dimension bound for arbitrary complex encodings, and it does not invalidate the earlier abstract model with other phase periods. This work gives no uniform scalar-linear point encoder outside the stated obstruction.

## Verification

The archive contains 94 local Lean modules including the 17 new modules, Lean and mathlib v4.29.1 pins, the Lake manifest, build log and SHA-256 checksums. The new namespace is `CompactDualSpectrum.Seventy`. With Lean installed, run the following in the extracted SeventyCoordinates directory.

~~~sh
lake exe cache get
lake build
lake env lean PrimeSeventyCode.lean
~~~

The final command prints exact example coefficients. The strict build completed with 3,759 jobs. The 452 axiom reports for the project and its local dependencies use only Lean's standard propositional extensionality, classical choice and quotient soundness.
