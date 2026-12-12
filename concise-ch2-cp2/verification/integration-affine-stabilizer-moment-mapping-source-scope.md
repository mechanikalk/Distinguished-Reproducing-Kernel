# Affine stabilizer moment: exact source scope

The checked private candidate targets the **whole contextual proposition CDI3462–3481**, stable ID `CDI:signed-moment-map-packets:proposition:affine-stabilizer-moment-readout`. There are exactly two displayed conclusions: the arbitrary frame-generator readout and its signed-central-generator radial specialization. No component is counted as a separate whole assertion.

The source's moment is defined algebraically at CDI3337–3359 by `i h(Az,z)/h(z,z) = i trace(A P_z)`. This definition is used independently of the preceding, still-open differential Hamiltonian identity. The carrier here is the actual signed rank-three model and its actual two-coordinate frame E. This is a contextual result; no new arbitrary-Hermitian-carrier classification or isometry transfer is claimed.

`tailPair` is the existing source overlap, linear in its first slot. `feature` maps the same two coordinates into actual `EuclideanSpace ℂ (Fin 2)`. `tailPair_eq_inner` reverses Mathlib's conjugate-linear first-slot convention explicitly; `tailPair_self` identifies the self-pairing with the genuine Euclidean norm square. The ordinary Pi supremum norm is never substituted for the manuscript's Hermitian norm.

The input `A : Module.End ℂ Affine` is constrained only by `FrameSkewAdjoint A`, the complete forall-u,v skew-adjoint identity for the actual frame pairing. `tail` and `includeTail` are constructed complex-linear maps; `extend A = includeTail ∘ A ∘ tail` acts by zero on the base line and by A on the frame. `extend_base` and `extend_affine` prove those actual actions. `extend_skew` and `extend_local_skew` derive the full homogeneous skew-adjoint property, rather than assuming it for an unrelated operator. No trace-zero restriction is imposed.

`localForm = epsilon • signedForm` is explicitly the earlier diag(epsilon,1,1) convention, tied by `localForm_apply` to canonical `HamiltonianNormalization.sourceForm`. `affineRay` is an actual projectivization point with a proved nonzero homogeneous lift. `affineMoment` is the existing `ProjectorCovariance.rayMoment` on that quotient. `affineMoment_trace` gives its actual endomorphism trace and `affineMoment_later_convention` identifies the local form and later diag(1,epsilon,epsilon) quotient moments using proved nonzero global-form scaling. Neither identification assumes the desired readout.

The first source conclusion is `affineMoment_formula`: i epsilon times the actual frame pairing divided by B. The signed generator is the constructed operator `centralFrame compact = (-epsilon*i) • id` on the two-dimensional frame. `centralFrame_skew` derives its admissibility. `centralFrame_readout` and `centralFrame_readout_real` prove exactly norm²/(1+epsilon norm²), including its real-valued interpretation.

The full endpoint `affine_stabilizer_moment_readout` retains `B(u,u) != 0`, proves the actual ray nonnull, proves the block skewness and moment realness, and includes both displayed formulas. This is stronger algebraic coverage than the physical face, not a claim to geometric meaning at a null pole. `Physical` additionally means B>0 in the actual real self-pairing. `physical_nonnull` derives the denominator guard. `compact_physical` covers the entire compact affine chart; `noncompact_physical_iff` is exactly the open Euclidean unit ball. `physical_stabilizer_moment_readout` supplies both source formulas on those physical domains without a separate assumed nonnull condition.

Suggested future mapping, only after a canonical successor and root full audit:

- Whole assertion: `affine_stabilizer_moment_readout`, with `physical_stabilizer_moment_readout` and actual quotient/trace/form-convention supports.
- Component 1, CDI3466–3468: `affineMoment_formula`, using the whole endpoint to retain the source's unitary-generator and nonnull domain.
- Component 2, CDI3470–3479: `centralFrame_readout_real`, supported by actual generator definition/skewness and Euclidean self-pairing.

This would change whole coverage by one and component coverage by two. It leaves the Hamiltonian identity, radial geodesic corollary CDI3510–3529, whole internal ProofMember certification, scalar foundations and manifold/differential-form construction untouched. The current private candidate is **not integrated or promoted**.

The canonical successor is `Concise.AffineStabilizerMoment`; its complete source and compiled declarations are preserved under the literal namespace rename. Main verification and promotion are separate guarded root actions.
