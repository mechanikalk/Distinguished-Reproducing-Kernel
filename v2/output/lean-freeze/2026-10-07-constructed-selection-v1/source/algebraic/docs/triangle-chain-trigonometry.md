# Triangle And Chain Trigonometry

Status: C2.1 manuscript layer developed; C2.2 manuscript layer developed for
complex geodesics, chains, chain cross-ratios, and chain incidence; C2.10
catalogue extraction developed.

The manuscript now organizes pair invariants, polar spread, triple phase, and
the three-point Gram identity into a CH2-native triangle calculus.  The point
triangle layer includes the normalized Gram constraint, denominator-free
spread numerators, cyclic vertex-spread laws, and Pythagoras specializations.
The boundary and chain triangle layers are typed separately because null
vertices do not admit non-null quadrance.

## Triangle Types

| Type | Vertices | Primary invariants |
| --- | --- | --- |
| point triangle | three non-null projective points | three pair quadrances, triple phase, side-polar vertex spreads |
| ideal triangle | three boundary points | boundary pair kernels, boundary triple phase, chain test |
| chain triangle | three positive poles or chains | three polar spreads, pole triple phase, pole-triangle identities |
| mixed triangle | points/chains/boundary points | legal primitives from the stratum interaction table plus mixed triple phase when defined |

## Manuscript Theorems

| ID | Status | Statement |
| --- | --- | --- |
| TRI.1 | proved | Three non-null projective points have a Hermitian Gram determinant identity determined by the three pair numerators/diagonals and the triple product. |
| TRI.2 | proved | The normalized triangle constraint is `D/(a1a2a3)=q12+q23+q31-2+Theta`. |
| TRI.3 | proved | The triple phase modulus satisfies `Omega*conj(Omega)=(1-q12)(1-q23)(1-q31)`. |
| TRI.4 | proved | The vertex-spread cofactor formula expresses `1-s_i` by a side-polar cofactor quotient. |
| TRI.5 | proved | The cyclic Hermitian spread law gives `q31 q12 s1 = q12 q23 s2 = q23 q31 s3 = D/(a1a2a3)`. |
| TRI.6 | proved | The Hermitian Pythagoras theorem is the specialization `s_i=1`. |
| TRI.7 | proved | Ideal boundary triples have determinant `-T-conj(T)` and lie on a chain exactly when the boundary triple product is purely imaginary. |
| TRI.8 | proved | Mixed triangle incidence and triple-phase readouts descend projectively on their typed domains. |
| CHN.1 | proved earlier | Chain incidence `h(x,p)=0` is projectively invariant and compatible with polar spread. |
| CHN.2 | proved in complex-geodesic section | The pole-pair determinant/polar-spread sign classifies interior intersection, boundary tangency, and disjointness of complex geodesics. |
| CHN.3 | proved in complex-geodesic section | Two distinct boundary points determine a unique chain. |
| CHN.4 | proved in triangle section | Chain-triangle identities are the positive-pole version of the point-triangle Gram identities. |
| CHN.5 | proved in triangle section | Two chains meet/tangent on the boundary precisely when the positive-pole pair determinant `Delta_H(p,q)` vanishes. |
| CHN.6 | proved in cross-ratio section | Chain cross-ratios descend projectively and satisfy endpoint symmetries. |
| CHN.7 | proved in cross-ratio section | The chain cross-ratio agrees with the intrinsic cross-ratio in the two-dimensional chain plane. |
| CHN.8 | proved in covariance section | Hermitian-unitary maps send `L_p` to `L_gp` and chains `C_p` to `C_gp`. |

## Remaining Work

The triangle and complex-geodesic/chain calculus is developed enough for the
manuscript and has been incorporated into the polynomial catalogue.  Remaining
work belongs to proof completion and final restructuring:

- Lean proofs replacing the Stage 7 target tags;
- final manuscript restructuring under C2.12.

Every theorem must still declare its stratum domain before naming an
invariant.  Boundary vertices use boundary primitives, not non-null quadrance.

Lean-facing target:

```text
formalization/Stage7CH2TriangleChainTarget.lean
```
