# Three complex coordinates on P-256

**Three entries suffice to distinguish every point.** Both encoders below use only the given point. A fixed complex matrix implements negation for each encoder. Lean proves that doubling fails in each of the two models tested.

For the full scalar action, Lean gives a stronger result that is independent of these particular formulas. When the entries lie in the harmonic field \(H\) defined below, an injective affine encoding needs at least **four** coordinates. An injective projective encoding needs at least **five homogeneous coordinates**, even with a fresh scale factor at every point. These are lower bounds. This project does not construct a direct scalar-linear encoding at either bound.

## Two exact encoders

Write \(p\) for the coordinate modulus and \(n\) for the group order as in [NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). The Lean sources include the arithmetic proofs used for the order and the curve. For a finite point, take the usual representatives \(0\le x,y<p\) and set

\[
 A_j(x)=(1+x+x^j)^{-3},\qquad
 (a,b,c)=(A_2(x),\ \epsilon(y) A_3(x),\ A_4(x)),\qquad
 \epsilon(y)=\begin{cases}1&y<p-y,\\-1&y\ge p-y.\end{cases}
\]

The three real readings are zero at the identity \(O\). The formula for \(A_j\) evaluates the compact kernel at \((x,x^j)\) against \((1,1)\). The sign changes under \(P\mapsto -P\), and \(|b|\) determines the abscissa because the denominator is strictly increasing. The signed reading already separates the two ordinates. See [PrimeDirectCode.lean](PrimeDirectCode.lean) and [PrimeThreeExample.lean](PrimeThreeExample.lean).

With \(\omega=e^{2\pi i/3}\), let \(D\) be the unnormalized Fourier matrix

\[
 D=\begin{pmatrix}
 1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega
 \end{pmatrix}.
\]

| Model | Representative | Image of \(O\) | Negation before \(D\) |
|---|---|---|---|
| Affine \(\mathbb C^3\) | \(V(P)=D(a,b,c)^t\) | \((0,0,0)\) | \(\operatorname{diag}(1,-1,1)\) |
| Projective \(\mathbb{CP}^2\) | \(U(P)=D(1,a+\omega c,\omega b)^t\) | \([1:1:1]\) | \(\operatorname{diag}(1,1,-1)\) |

Conjugating the indicated diagonal map by \(D\) gives the negation matrix on the output. The two collections of representatives each span \(\mathbb C^3\). This statement concerns their complex linear span. For \(V\) the last two coordinates are conjugate. For \(U\) all three coordinates of the chosen representative are nonreal at the verified point with \(x=8\). At \(O\) the vector \(U(O)\) is nonzero, as required for a projective point. Applying \(D^{-1}\) recovers the first coordinate 1, which fixes the scale. No conic constraint enters the dimension bounds.

The executable functions [complexPairs](PrimeThreeFourier.lean) and [projectivePairs](PrimeThreeProjective.lean) return three rational pairs. Each pair \((r,s)\) means \(r+s\omega\). The input is a pair of canonical integers wrapped in Lean's option type, or the empty option for \(O\). The proofs apply to valid P-256 points. These evaluation functions do not check curve membership. For the two verified points over \(x=0\) the affine outputs are \((3,0,0)\) and \((1,-2\omega,-2\omega^2)\). Both are computed without a scalar input.

## What fails for doubling

* [PrimeThreeDoubling.lean](PrimeThreeDoubling.lean) rules out every complex affine map \(V(P)\mapsto T V(P)+b_0=V(2P)\). The identity forces the offset to vanish. Undoing the Fourier transform and projecting the coefficients onto the rationals would give a rational three-dimensional linear action with a genuine eight-cycle.
* [PrimeThreeProjectiveDoubling.lean](PrimeThreeProjectiveDoubling.lean) rules out \(T U(P)=s_P U(2P)\) with each \(s_P\ne0\). This also holds for any separating homogeneous triple in a common odd-order cyclotomic field \(\mathbb Q(\zeta_m)\). The entries of \(T\) may be arbitrary complex numbers. [PrimeThree.lean](PrimeThree.lean) gives the corresponding theorem for the actual map of projective points.

The eight-cycle comes from iterating doubling at the stride proved in [PrimeDirectEight.lean](PrimeDirectEight.lean). Over the rationals and over an odd-order cyclotomic field, \(\Phi_8(X)=X^4+1\) remains irreducible of degree four. A genuine eight-cycle is impossible in dimension three by Cayley–Hamilton. For a cycle up to scale, [PrimeThreeNormalize.lean](PrimeThreeNormalize.lean) first converts it to an exact cycle on a space of at most the same dimension.

## What fails for all nonzero scalars

The larger field is
\[
 H=\bigcup_{m\ {\rm odd}}\mathbb Q(\zeta_{4m}).
\]
It includes \(i\), rational constants and the Fourier phases of periods \(p\) and \(n\). It is closed under field operations, conjugation, the compact kernel and finite recursions using these operations. See [PrimeDirectHarmonics.lean](PrimeDirectHarmonics.lean). The general dimension proof uses only membership of all output entries in this field. It allows arbitrary complex matrices, one per scalar. The formulas do not need to satisfy extra compatibility assumptions across scalars.

1. Since \(16\mid n-1\), [PrimeThreeCycle.lean](PrimeThreeCycle.lean) proves that some scalar has an orbit returning at step 16 and missing at step 8. It fixes the identity.
2. [PrimeThreeDescent.lean](PrimeThreeDescent.lean) projects the complex linear equations to \(H\). For projective representatives one linear functional avoids annihilating any of the finitely many nonzero scale factors.
3. For an exact cycle \(x\), the nonzero vector \(A^8x-x\) changes sign under \(A^8\). This produces a nonzero invariant subspace with \(A^4=iI\) or \(A^4=-iI\). The determinant on that subspace has sixteenth power 1. Every sixteenth root in \(H\) has fourth power 1, so the subspace dimension is divisible by four. This gives at least four affine coordinates after centering at \(O\). See [PrimeThreeDimension.lean](PrimeThreeDimension.lean).
4. The projective identity gives a fixed line. If its sixteenth-power multiplier agrees with the cycle's, normalization fixes a vector on the line and the sign-changing subspace excludes it. If the multipliers differ, the cycle's eigenspace already excludes the fixed line. Either way one more dimension is needed. See [PrimeThreeFixed.lean](PrimeThreeFixed.lean) and [PrimeThreeBounds.lean](PrimeThreeBounds.lean).

The sixteen-cycle tests the **full** scalar family. It does not rule out doubling alone for every triple over the larger field \(H\). The doubling theorem above uses the smaller odd-order field or the specific rational readings. The theorem `unrestricted_three` in [PrimeThree.lean](PrimeThree.lean) records that a three-coordinate scalar representation exists abstractly if the field restriction is dropped. It uses a noncomputable identification with the scalar group. Neither executable encoder provides this identification or a way to recover a hidden scalar.

## Reproduce

The archive includes all local sources, Lean and mathlib v4.29.1 pins, a Lake manifest, the build log and SHA-256 checksums. From the extracted ThreeCoordinates directory with Lean installed, run

```sh
lake exe cache get
lake build
lake env lean PrimeThreeFourier.lean
lake env lean PrimeThreeProjective.lean
```

The two final commands print the example rational pairs. The build treats warnings as errors. The included build log contains 359 axiom reports across this project and its local dependencies, all confined to Lean's standard axioms of propositional extensionality, choice and quotient soundness.
