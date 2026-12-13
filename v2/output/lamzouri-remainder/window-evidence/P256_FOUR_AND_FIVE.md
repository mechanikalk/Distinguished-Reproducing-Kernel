# Four affine and five homogeneous coordinates on P-256

**Both dimension bounds are sharp for abstract scalar actions over the harmonic field.** The direct compact-kernel encoder also attains full span in both dimensions. It cannot realize doubling, even if a complex matrix is allowed to rescale every projective output separately.

| Lean result | Four affine entries | Five homogeneous entries |
|---|---|---|
| Minimum for an injective abstract representation of all nonzero scalars over \(H\) | 4 | 5 |
| Abstract action | Invertible linear map | Invertible block matrix on \(\mathbb{CP}^{4}\) |
| Direct Fourier encoder | Injective and spans \(\mathbb C^4\) | Projectively injective and representatives span \(\mathbb C^5\) |
| Direct negation | \(v\mapsto-v\) | \([1:v]\mapsto[1:-v]\) |
| Direct doubling | No affine map | No projective matrix |

The minimum dimensions concern the field
\[
 H=\bigcup_{m\ {\rm odd}}\mathbb Q(\zeta_{4m}).
\]
The coordinate entries must be in \(H\). The matrices used in the lower bounds may have arbitrary complex entries. The statements concern \(P\mapsto kP\) for nonzero residues \(k\bmod n\). They do not assert a linear action of additions \(P\mapsto P+Q\).

## Why four coordinates suffice abstractly

The group order \(n\) and the field modulus \(p\) have distinct roles. The parameters follow [NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). The Lean dependencies include proofs of the primality and order facts used below.

Write \(N=n-1=16m\) with \(m\) odd, \(L=N/4=4m\). Choose a primitive \(N\)-th root \(\zeta\) and put \(\eta=\zeta^4\). The shift
\[
 R(x_0,x_1,x_2,x_3)=(\eta x_3,x_0,x_1,x_2)
\]
has \(R^4=\eta I\) and \(R^N=I\). Its first five states on the first basis vector are
\[
 e_0,\ e_1,\ e_2,\ e_3,\ \eta e_0 .
\]
Every entry is zero or an \(L\)-th root of unity and hence belongs to \(H\). The functional
\[
 x_0+\zeta x_1+\zeta^2 x_2+\zeta^3 x_3
\]
takes the values \(\zeta^r\) along this orbit. This proves the distinctness of the first \(N\) states. See [PrimeTightRotation.lean](PrimeTightRotation.lean).

[PrimeTightUpper.lean](PrimeTightUpper.lean) uses an abstract additive identification of the point group with \(\mathbb Z/n\mathbb Z\) and a faithful multiplicative character. Every nonzero scalar then acts by a power of the same shift. The identity is assigned zero. Prepending a 1 gives \([1:v(P)]\) and lifts each matrix \(T\) to \(\operatorname{diag}(1,T)\), as proved in [PrimeTightLift.lean](PrimeTightLift.lean).

The identification and the choice of a character are noncomputable in this proof. The statement `RotationModel.syntax_mem` checks the project's finite-harmonics predicate. That predicate quantifies over expressions **after** fixing the point. It therefore allows a different constant for each input. It gives no uniform method to choose that constant from \((x,y)\). The construction supplies neither a point-only algorithm for these abstract labels nor a scalar-recovery algorithm.

## Why the fourth power matters

The earlier [dimension bounds](PrimeThreeBounds.lean) follow from a sixteen-cycle. The new [rigidity theorem](PrimeTightRigidity.lean) shows that, at the minimum affine dimension, a quarter-turn is forced. If a scalar action \(f\) has a sixteen-cycle and the encoder realizes it affinely, then there is a single \(u\in\{i,-i\}\) satisfying
\[
 v(f^4(P))-v(O)=u\bigl(v(P)-v(O)\bigr)
\]
for every point \(P\). Here \(f^4\) denotes four iterations. The same choice of sign works on every orbit. The proof uses a nonzero eigenspace of the fourth power, whose dimension must already be four.

## What can be evaluated directly

For a valid finite point in canonical coordinates define \(\epsilon=1\) if \(y<p-y\) and \(-1\) otherwise. Compute the four signed compact responses
\[
 (a,b,c,d)=(A_2,A_3,A_4,A_5),\qquad A_j=\epsilon(1+x+x^j)^{-3}.
\]
Use zero readings at the identity. The four Fourier coordinates are
\[
 (a+b+c+d,\ a-c+i(b-d),\ a-b+c-d,\ a-c-i(b-d)).
\]
Their exact rational pairs are returned by `kernelPairs` in [PrimeTightKernel.lean](PrimeTightKernel.lean). The homogeneous version `homPairs` in [PrimeTightDirect.lean](PrimeTightDirect.lean) prepends \((1,0)\). Neither routine takes a scalar. Their inputs are the empty option for the identity or a pair of canonical integers wrapped in an option. The evaluation routines assume a valid curve point.

Four points with \(x=0,5,6,8\) witness full linear span. Including the identity adds the fifth direction for the homogeneous representatives. The first and third Fourier entries are real and the other two are conjugates. Full span describes the set of outputs over all points.

## Why doubling fails for the direct encoder

The output lies in \(\mathbb Q(i)\), contained in \(K=\mathbb Q(\zeta_{4pn})\). This larger field already includes all phases of periods \(p\) and \(n\). Finite field operations, conjugation, powers and the normalized compact kernel on entries of \(K\) stay inside \(K\).

The [certified period of doubling](PrimePlanePeriod.lean) is \((n-1)/2\). It has prime divisor 71, which does not divide \(4pn\). Consequently \(\Phi_{71}\) remains irreducible over \(K\). Any separating projective representation over \(K\) implementing doubling must have at least \(71-1=70\) homogeneous coordinates. An affine map in four coordinates lifts to a homogeneous map in five, so this rules out both direct proposals.

More generally, [necessary_period](PrimeTightObstruction.lean) proves that if the representatives lie in \(\mathbb Q(\zeta_M)\) and have \(d\) homogeneous entries, each prime \(q>d+1\) dividing the doubling period must divide \(M\). The proof uses [prime-order projective cycles](PrimeTightPrime.lean) and [descent of the doubling action](PrimeTightPeriod.lean). The bound 70 is a lower bound for the smaller field \(K\). It does not apply to the entire field \(H\).

## Verification

The main file [PrimeTight.lean](PrimeTight.lean) contains the two least-dimension theorems, the simultaneous realization, the quarter-turn law, and the direct projective obstruction. All declarations are in the namespace `CompactDualSpectrum.Tight` for the new files.

The archive includes the 89 local Lean modules, pinned Lean and mathlib v4.29.1, the Lake manifest, a build log and checksums. From the extracted FourAndFive directory run

```sh
lake exe cache get
lake build
lake env lean PrimeTightKernel.lean
lake env lean PrimeTightDirect.lean
```

The last two commands evaluate the exact coordinate pairs. The strict build completed with 3,745 jobs. Of 391 axiom reports, one used no axioms and the remainder used only Lean's standard axioms of choice, propositional extensionality and quotient soundness.
