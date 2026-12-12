# Canonical frame-completion extension

The canonical source is the exact namespace-only rewrite of the frozen
`Concise.FrameCompletionExtensionDraft` source. The logical hypotheses and proof
bodies are unchanged.

The prior `FrameCompletion` API required a supplied complex-linear equivalence
fixing every vector of the number line. This module constructs that equivalence
for a precise family of vector-calibrated frames. For r₂ ≠ 0 and t₂ ≠ 0,

    E(v) = v + (v₂ / r₂) • (t − r)

is a complex-linear equivalence; its inverse is the same formula with r and t
interchanged. It fixes each vector v with v₂ = 0 and sends r to t. The theorem
`extension_exists` states existence using transversality to the actual number
line. `auxiliary_equivalence_exists` transports all six frame/input atoms with
no supplied-E argument. The four frame points are exactly O, X, r, O+X+r and
O, X, t, O+X+t, not arbitrary fourth projective points. The general-position
theorem verifies all four no-three-collinear conditions for this frame family.

The addition, negation, subtraction, multiplication and externally Nat-indexed
power endpoints also have no supplied-E argument. They retain both transverse
auxiliary vectors, the same original input vectors on the number line, and
recursive `Valid` for every node in the original literal incidence tree. They
derive target-tree validity and projective equivalence of the two actual
outputs from construction transport. The operation wrappers derive final
output incidence from the actual last meet; the general tree theorem keeps an
explicit output-incidence hypothesis. The original standard frame is included
by `auxiliaryFrame_standard`.

This removes one extra supplied map premise within this calibrated family. It
does not construct the field or module from an uncoordinatized incidence
structure. The map and inverse use existing complex division, linear algebra,
and field laws; the frame uses the specified vector sum. Neither arbitrary
projective calibration, arbitrary-completion extension, Hermitian isometry,
hyperbolic-ball closure, nor actual-state event covariance is proved here.
The domain is the full projective extension, with validity guards. There is no
new geometric `ProofMember` or whole-source internal-certification claim.

The seven compiled dependency checks retain literal construction/duality
transport and join/meet uniqueness on the operation routes. They exclude the
coordinate/readout algebra correctness shortcuts, finite coefficient truth
bridges, and quotient interpretation paths listed in `main-route-config.json`.
All module-owned generated declarations are included in the independent
builtin-vs-memo axiom comparison; nonempty geometric foundation sets are
reported per declaration without an empty-axiom geometry claim.
