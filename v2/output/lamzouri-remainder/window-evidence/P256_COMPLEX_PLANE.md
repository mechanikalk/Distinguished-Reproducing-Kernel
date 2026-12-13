# P-256 in the complex projective plane

**The same conic supports two different ways to label points.** One makes every translation projective linear. The other makes every nonzero scalar multiplication projective linear. If a single projection into \(\mathbb{CP}^2\) is required to make both translation by \(G\) and doubling projective linear, the projection is constant.

The exact minimum for those two actions together is \(m=(n-1)/2\) homogeneous coordinates over \(\mathbb C\), or projective dimension \(m-1\). Here \(n\) is the order of the P-256 base point, as specified in [NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) and verified in the included Lean development.

## Why three coordinates can sometimes work

Start with the additive group modulo seven. Let \(\zeta=e^{2\pi i/7}\) and put
\[
 F(k)=[\zeta^k:\zeta^{2k}:\zeta^{4k}].
\]
The ratio of the second coordinate to the first is \(\zeta^k\), so the seven directions are distinct. Translation by one uses the diagonal matrix with entries \(\zeta,\zeta^2,\zeta^4\). Doubling rotates the three coordinates
\[
 F(2k)=[\zeta^{2k}:\zeta^{4k}:\zeta^{8k}]
       =[\zeta^{2k}:\zeta^{4k}:\zeta^k].
\]
The rotation closes because \(8\equiv1\pmod7\). See `seven_model` in [PrimePlaneSharp](PrimePlaneSharp.lean).

## The field matters

The [usual projective cubic](https://math.mit.edu/classes/18.783/2022/LectureNotes1.pdf#page=1) for P-256 lies in \(\mathbb P^2(\mathbb F_p)\), with equation \(Y^2 Z=X^3-3XZ^2+bZ^3\). An embedding of the field into \(\mathbb C\) would take \(p\cdot1=0\) to a false equality. We therefore study maps of the finite group into a new space of complex directions. No field embedding or lift of the whole cubic is assumed.

[PrimePlaneSolinas](PrimePlaneSolinas.lean) separately treats the plane over the actual P-256 field. The order of \(\mathrm{GL}_3(\mathbb F_p)\) has gcd 48 with \(n-1\) and gcd 1 with \(n\). Consequently no injective projective encoding over that field can implement doubling or translation by \(G\) via a fixed invertible matrix.

## Two complex models

Use the quadratic embedding of a projective line into a conic
\[
 [a:b]\longmapsto[a^2:ab:b^2],\qquad
 V(z)=[1:z:z^2],\quad XZ=Y^2 .
\]
Here the input coordinates are complex. This construction introduces no implicit conversion from the earlier 3-adic torsion chart.

| Choice of parameter | Linear action on the conic | Lean result |
|---|---|---|
| A faithful additive character \(z(P)\) with \(z(P+Q)=z(P)z(Q)\) | Translation by \(Q\) is diagonal with entries \(1,z(Q),z(Q)^2\). Doubling is the degree-two map \([X:Y:Z]\mapsto[X^2:Y^2:Z^2]\). | [exists_conic_model](PrimePlaneConic.lean) |
| A faithful multiplicative character of the nonzero scalar residues, extended by zero and pulled back along a cyclic group identification | For every \(k\not\equiv0\pmod n\), one diagonal matrix implements \([k]\). | [exists_scalar_conic](PrimePlaneScalars.lean) |

These are noncomputable existence theorems. The underlying identification with residues uses the inverse of \(k\mapsto[k]G\). The proofs provide no efficient evaluation of these labels from ordinary curve coordinates. The scalar construction also works on a complex projective line before the conic embedding.

## Why the minimum is exact

The main declarations are `CP2_constant` and `exact_minimum` in [PrimePlane](PrimePlane.lean). We count the \(d\) entries of a homogeneous vector in \(\mathbb C^d\). The space of directions is \(\mathbb{CP}^{d-1}\).

1. **A collision is fatal.** The base point generates a cycle of prime length \(n\). If the next label is determined by the current one, equality at two different indices propagates around the cycle and makes every label equal. Hence any nonconstant projection with a translation rule is injective. This uses [step rigidity](PrimeCompressedAction.lean).
2. **Normalize the translation.** Let \(v\) represent the identity, and let \(A\) implement translation. Rescaling \(A\) by a single complex number gives \(A^n v=v\). Another matrix \(B\) realizing doubling then satisfies \(BA^i v=b_i A^{2i}v\), where every \(b_i\ne0\) may be different. This is the only compatibility required. See [PrimePlaneOrbit](PrimePlaneOrbit.lean).
3. **Track the Fourier support.** For \(u^n=1\), let \(F_u=\sum_{i=0}^{n-1}u^i A^i\). A nonzero \(F_uv\) is an eigenvector of \(A\) with eigenvalue \(u^{-1}\). Choose an \(n\)-th root \(r\) for which \(\sum_i r^i b_i\ne0\). Such a root exists by [finite Fourier inversion](PrimePlaneRoots.lean). The key identity is
   \[
   F_u B F_{r u^2}v=\left(\sum_i r^i b_i\right)F_u v .
   \]
   Thus a nonzero mode \(u\) forces the mode \(r u^2\). Since \(Av-rv\ne0\), Fourier inversion applied to that difference gives a starting mode with \(ru\ne1\). Multiplying each successive frequency by \(r\) gives ordinary repeated squaring. See [PrimePlaneAverage](PrimePlaneAverage.lean) and [PrimePlaneDimension](PrimePlaneDimension.lean).
4. **Count distinct eigenvalues.** The root \(ru\) has prime order \(n\). Its repeated squares give exactly \(\operatorname{ord}_n(2)\) distinct values before the first return. Their corresponding eigenvectors are linearly independent. The [order certificate](PrimePlanePeriod.lean) proves
   \[
   d\ \ge\ \operatorname{ord}_n(2)=\frac{n-1}{2}
   =57896044605178124381348723474703786764998477612067880171211129530534256022184.
   \]
5. **Attain the bound.** With \(m=(n-1)/2\), take coordinates \(z(P)^{2^i}\) for \(0\le i<m\) in the translation character. The first two coordinates have ratio \(z(P)\). Translation is diagonal, and doubling rotates the coordinates because \(2^m\equiv1\bmod n\). [PrimePlaneSharp](PrimePlaneSharp.lean) constructs invertible maps. [PrimePlaneJoint](PrimePlaneJoint.lean) links the lower bound to Mathlib projective points.

## What the compact kernel retains

In the chosen affine chart of the translation model, the probe at \([1:1:1]\) gives
\[
 K(z)=(1+z+z^2)^{-3},\qquad \overline{K(z)}=z^6 K(z).
\]
Since \(z^n=1\) and \(\gcd(n,6)=1\), the denominator is nonzero and the full complex response is injective. On opposite points the responses are conjugate and their magnitudes agree. [PrimePlaneKernel](PrimePlaneKernel.lean) proves the identities and [conic_kernel_on_curve](PrimePlane.lean) applies them to P-256. This response uses the normalized chart and the selected probe. It is not an intrinsic distance on arbitrary projective representatives.

The dimension result concerns two fixed projective linear updates on one encoding. It gives no general lower bound for nonlinear algorithms or for computing discrete logarithms.

## Verification

The archive includes the project sources, a pinned Mathlib manifest, the strict build log, and SHA-256 checksums. With Lean v4.29.1 installed, run these commands from the extracted project directory.

~~~sh
lake exe cache get
lake build
~~~

The Lean namespace is `CompactDualSpectrum.Plane`. The audited declarations depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
