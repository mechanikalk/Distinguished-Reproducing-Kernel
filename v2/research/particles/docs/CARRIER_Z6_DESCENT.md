# Carrier/frame action, determinant comparison and charge descent

This milestone, followed by [the full mode action](FULL_MODE_ACTION.md),
extends the standalone package using the already frozen
construction. It does not add physical assumptions, custom axioms or
placeholder proofs. All eight new modules disable automatic implicit-variable
creation. Existing valid-frame and admitted-state hypotheses retain their
original meaning.

## What is derived from the construction

Write W = C^2 and E = W direct-sum C. The rank-three coordinate index is
literally `Fin 2 ⊕ Fin 1`, matching the existing carrier constructor. The
rank-two index is `Fin 2`. This uses the same rank-three carrier up to the
coordinate ordering used by the homogeneous kernel; the ten-dimensional
cubic section space is a different representation.

The existing frame covariance supplies

\[
 U\longmapsto (\operatorname{diag}(U,1),U),\qquad
 F(\det(U)\delta,Uu)=U F(\delta,u).
\]

Consequently the carrier determinant and the frame determinant have the same
character. This is calculated from `IntrinsicDeterminantLine.carrier` and
`ActualSuccessorCovariance.companion_unitary_covariance`, not postulated as
a relation between independent groups. The existing state transport satisfies
the identity and composition laws. `AdmittedAction` proves preservation of
the original admitted-state domain and constructs its group action. The
successor is equivariant on that same domain. The generated return itself has determinant
one, and its new typed carrier is exactly the existing `fullCarrier`.

Main declarations in `Particles.SharedCarrierFrame`:

- `carrier`, `carrier_det`
- `frame_covariance`, `frame_det_character`
- `act_one`, `act_mul`, `successor_equivariant`
- `returnFrame_det`, `returnCarrier_eq_existing`

## Which group the determinant comparison defines

For independent unitary matrices A on E and B on W, the character on the
comparison of their determinant lines is

\[
 \chi(A,B)=\det(A)/\det(B).
\]

`DeterminantComparison.fixes_comparison_iff` proves that fixing any nonzero
comparison is equivalent to membership in its kernel. Thus its automorphism
group is the determinant fiber product

\[
 G_= = \{(A,B)\in U(3)\times U(2):\det A=\det B\}.
\]

The actual shared covariance maps into this group. Its image is exactly the
pairs satisfying A = diag(B,1). `ProductConvention.shared_not_surjective`
proves this image is proper, using the pair (diag(-I2,1),I2): it preserves the
determinant comparison but is not a simultaneous shared frame change.

This is a proved scope boundary. Preserving the determinant comparison does
not establish preservation of every kernel, anchor, companion or successor
field. No independent SU(3) and SU(2) mode action is inferred from the
existence of the comparison automorphism group.

For a unitary frame, the dual representation is entrywise conjugation.
`UnitaryTools.conjugate` is a group homomorphism and its determinant is the
inverse determinant. `DeterminantComparison.dualEquiv` therefore identifies
G_= with

\[
 G_\times=\{(A,B):\det A\det B=1\}=S(U(3)\times U(2)).
\]

This uses conjugation of the frame; matrix inversion alone reverses
multiplication and would not define the required representation.

## The full Z6 quotient calculation

The package defines SU(n) as the determinant-one subgroup of its concrete
unitary matrix group. It constructs two covers from SU(3) x SU(2) x U(1):

\[
 \Phi_=(A,B,z)=(z^2A,z^3B),\qquad
 \Phi_\times(A,B,z)=(z^2A,z^{-3}B).
\]

Both are proved homomorphisms and surjective. Surjectivity uses the explicitly
constructed circle element `exp(i arg(d)/6)` for a required determinant d;
existence of roots is not supplied as an assumption. The two kernels are

\[
 \ker\Phi_= =\{(z^{-2}I_3,z^{-3}I_2,z):z^6=1\},
\]

\[
 \ker\Phi_\times =\{(z^{-2}I_3,z^3I_2,z):z^6=1\}.
\]

They are equal: on sixth roots, z^3 = z^-3. The kernel commutes with every
cover element. An explicit primitive sixth root supplies an isomorphism
with the multiplicative form of `ZMod 6`, and its cardinality is proved to
be six. The first isomorphism theorem then gives the full quotient.

| Declaration | Result |
| --- | --- |
| `RankPairQuotient.cover_surjective` | Onto G_= |
| `RankPairQuotient.mem_cover_kernel` | Exact three-component kernel formula |
| `RankPairQuotient.kernelEquivZ6` | Kernel isomorphism with Z/6Z |
| `RankPairQuotient.kernel_card` | Exactly six kernel elements |
| `RankPairQuotient.quotientEquiv` | Cover/kernel isomorphic to G_= |
| `ProductConvention.productCover_surjective` | Standard cover onto G_x |
| `ProductConvention.mem_product_kernel` | Standard product-convention kernel |
| `ProductConvention.product_kernel_eq` | The two kernels coincide |
| `ProductConvention.kernel_commutes` | Centrality |
| `ProductConvention.standardQuotientEquiv` | Standard cover/kernel isomorphic to G_x |

These are group isomorphisms. Continuity, smoothness and bundle-level global
actions have not been formalized here. In particular the chosen sixth-root
section is not asserted continuous.

## Charge descent from the kernel

For any homomorphism rho from the cover to a monoid, `ChargeDescent.descends_iff`
proves that rho factors through G_= exactly when the computed kernel acts
trivially. `descend` constructs that factor, `descend_apply` proves the
factorization and `descent_unique` proves uniqueness. `product_descends_iff`
transfers the same test to the standard product cover.

For a unitary representation with calculated central weights (t,w,k), the
shared convention gives the central action

\[
 z\longmapsto z^{k-2t-3w}I.
\]

`TensorCharge.weighted_descent` proves that this representation descends iff

\[
 6\mid(k-2t-3w)\quad\Longleftrightarrow\quad
 6\mid(k-2t+3w).
\]

The latter is the earlier `ChargeArithmetic.centralCongruence` definition.
The premise in this general theorem describes the central action of a
supplied representation; it is not a new assertion about particle content.
The following explicit representations discharge that premise by calculation:

| Representation of the cover | Kernel scalar | Descent class |
| --- | --- | --- |
| Line: z^k | z^k | k = 0 mod 6 |
| Carrier: z^k A | z^(k-2) | k = 2 mod 6 |
| Frame: z^k B | z^(k-3) | k = 3 mod 6 |
| Bifundamental: z^k (A tensor B) | z^(k-5) | k = 5 mod 6 |

`TensorCharge.tensor_weights` proves addition of the weights under the actual
Kronecker tensor representation. The carrier pullback has k=2, the shared
frame pullback k=3, the product-convention frame k=-3, and the common
determinant line k=6. These are integer circle weights in the specified
covering convention, not identifications of observed electric charge.

`normalized_central_congruence` expresses q=k/6 as

\[
 q=t/3-w/2+m,\qquad m\in\mathbb Z.
\]

Thus descent fixes a congruence class. It does not select m, a finite list of
rows, chirality, multiplicities, the paper's texture assignment, or the
electric-charge/hypercharge identification. The earlier arithmetic checks
are retained without promoting their chosen texture to a derived rule.

## Independence and verification

The 32 frozen upstream modules and the source PDF are unchanged. All new
proofs are under `Particles/`, with no dependency on a parent checkout.
`Particles.lean` imports the charge milestone through `Particles.TensorCharge`
and the admitted-state action through `Particles.AdmittedAction`.
The pinned Lean compiler, mathlib revision and dependency lock remain the
same as the initial standalone package.

`scripts/check.py` verifies the source manifest and dependency revisions,
builds the complete library with warnings as errors, and freshly audits the
transitive axioms of every local declaration. Only Lean's standard logical
axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted. Current
results and the source digest are recorded in `verification/last-run.json`;
the corresponding build and audit output is retained in the log files.

The subsequent [full-mode milestone](FULL_MODE_ACTION.md) constructs the
normalized packet on the unchanged admitted-state domain and proves its
preserving subgroup is exactly the shared U(2). It then constructs the
minimal compact comparison orbit, proves it is a proper extension, and derives
its full action and unique equivariant successor. Deriving a physically
selected particle space, its jet/readout, and its representation content
remains an obligation; the orbit construction is not such a selection theorem.
