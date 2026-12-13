# Direct compact-kernel coordinates for P-256

The encoder below is executable on the ordinary coordinates of every P-256 point. It is injective and makes negation projective linear. It does **not** supply the full scalar action. A separate Lean theorem rules out even projective doubling for the conic and class of finite harmonic operations specified below.

The project uses \(p\) for the field modulus and \(n\) for the order of the point group, following [NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). The local proofs of primality, point order and curve cardinality are included in the archive.

## Executable construction

The input is infinity or a pair of canonical least nonnegative integers \(x,y\) representing a point. The scalar index is absent. For any natural harmonic index \(j\), choose the lift \((x,x^j)\) and the fixed probe \((1,1)\) in the existing affine compact-kernel formula. Write
\[
 A_j(x)=\frac{1}{(1+x+x^j)^3},\quad
 u_j(P)=
 \begin{cases}
 0 & P=O,\\
 A_j(x)& y<p-y,\\
 -A_j(x)& y>p-y .
 \end{cases}
\]
Set \(C_j(P)=[1:u_j(P):u_j(P)^2]\). This choice uses integer representatives and a signed real response. The factor \(x^j\) is an ordinary power of a lifted integer. The broader impossibility result below also covers specified unit-circle Fourier phases.

[PrimeDirectCode](PrimeDirectCode.lean) proves correspondence with the compact kernel, exactness of the three rational outputs, and projective injectivity. The denominator is positive and strictly increasing with \(x\). The two possible ordinates have opposite signs under this convention, since the curve has no rational point of order two. The encoder assumes valid canonical input. It does not validate arbitrary pairs.

### Checked example

[PrimeDirectExamples](PrimeDirectExamples.lean) verifies the curve equation and nonsingularity at \(x=8\) with the ordinate
`82784132184742902406611976374283817475915538652053173371854007222633983132083`. For \(j=2\) the denominator is \(73^3=389017\). Lean computes

| Point | Exact output |
|---|---|
| \(P\) | \([1:-1/389017:1/151334226289]\) |
| \(-P\) | \([1:1/389017:1/151334226289]\) |
| \(O\) | \([1:0:0]\) |

[PrimeDirectSigns](PrimeDirectSigns.lean) proves for every \(j\) that an invertible complex matrix acting on \(C_j\) realizes \([k]\) on every point **if and only if** \(k\equiv 1\) or \(-1\bmod n\). Negation uses \(\operatorname{diag}(1,-1,1)\). The upper bound follows by projecting the conic from its fixed origin, comparing the fractional linear equations at opposite parameters, and using the finite order of the resulting permutation. See [PrimeDirectOdd](PrimeDirectOdd.lean).

## Limits of finite harmonic expressions

Use the coefficient field
\[
 H=\bigcup_{m\ {\rm odd},\,m>0}\mathbb Q(\zeta_{4m}).
\]
The fields are directed by divisibility. They contain Gaussian rationals and all roots of unity whose order divides \(4m\) for some odd \(m\). In particular all phases of periods \(p\) and \(n\), and their powers, are included. This field is closed under addition, subtraction, multiplication, division by nonzero quantities, conjugation, all natural powers, and the compact kernel wherever defined.

[PrimeDirectHarmonics](PrimeDirectHarmonics.lean) formalizes expression trees and finite iterations with different formulas and periods at different steps. [PrimeDirect](PrimeDirect.lean) allows the chosen expression, branch and finite iteration count to depend on the input. The key conclusions are

| Theorem | Scope |
|---|---|
| `harmonic_no_double` | For any injective \(P\mapsto[1:z(P):z(P)^2]\) with \(z(P)\in H\), no single invertible complex matrix realizes doubling. |
| `no_finite_harmonic_scalar_chart` | The specified expression language cannot realize the scalar-linear conic for all nonzero scalars. |
| `no_harmonic_diagonal` | With every homogeneous entry in \(H\), even an arbitrary number of coordinates cannot realize doubling by a fixed diagonal matrix. |
| `abstract_chart` and `must_leave_field` | An abstract scalar-linear conic exists. Every such conic needs at least one parameter outside \(H\). |

### Why an eight-cycle matters

1. The verified doubling period through the generator is \((n-1)/2\), divisible by eight. An iterate thus has an eight-cycle while still fixing infinity. See [PrimeDirectEight](PrimeDirectEight.lean).
2. For the parameter \(a=z(O)\), the two linear forms \(Y-aX\) and \(Z-aY\) take \([1:z:z^2]\) to the direction \([1:z]\) off the identity. A hypothetical projective action induces a fractional linear transformation on those parameters. See [PrimeDirectProjection](PrimeDirectProjection.lean).
3. Write \(M\) for the resulting two-by-two matrix. The invariant \(I=\operatorname{tr}(M)^2/\det(M)\) is a ratio of products of differences of four successive parameters and hence belongs to their field. An exact eight-cycle forces \((I-2)^2=2\). See [PrimeDirectTrace](PrimeDirectTrace.lean).
4. [PrimeDirectCyclotomic](PrimeDirectCyclotomic.lean) proves \(\sqrt2\notin H\). Otherwise a constituent field would contain a primitive eighth root of unity and would need at least twice its actual degree over \(\mathbb Q\). The contradiction is independent of the choice of complex matrix entries.

These are exact algebraic restrictions. They do not rule out every computable encoding, expressions with additional constants, general limits, or an arbitrary nondiagonal action away from the specified conic. The earlier abstract character construction relies on an inverse cyclic-group identification. No evaluation algorithm for that identification is supplied.

## A distinction between the two phase models

The earlier compact response \(K(z)=(1+z+z^2)^{-3}\) is injective on the additive phases of period \(n\). The nonzero labels in a normalized faithful multiplicative character model have period dividing \(n-1\), and \(3\mid n-1\). [PrimeDirectPoles](PrimeDirectPoles.lean) proves that two distinct points then have primitive cube-root labels. Both denominators vanish. These are poles of the mathematical response. Lean's convention \(0^{-1}=0\) assigns zero at both, so totalization also loses injectivity. This issue is separate from the signed, positive-denominator construction above.

## Reproduction

The standalone project contains the full local import closure, a Lean and Mathlib v4.29.1 manifest, strict build log and checksums. From the extracted project directory run

~~~sh
lake exe cache get
lake build
lake env lean PrimeDirectExamples.lean
~~~

The public entry point is `CompactDualSpectrum.Direct.encode`. It accepts a natural harmonic index and either `none` or `some (x,y)`. Its rational output can be evaluated directly. The abstract complex projective objects used in the correctness statements are mathematical specifications. The build treats warnings as errors and the axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
