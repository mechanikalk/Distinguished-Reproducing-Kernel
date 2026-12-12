# Constructed equivalence between transverse vector completions

This is a separate future-only draft. It is not part of the canonical
`FrameCompletion` integration or the current 102-source checkpoint.

The actual homogeneous carrier is `H = Fin 3 → ℂ`. The existing number line
is the line covector obtained by joining `O = [1,0,0]` and `X = [0,1,0]`.
`numberLine_incident_iff` proves its incident vectors are exactly those with
third coordinate zero. No substitute scalar readout defines this predicate.

For `r 2 ≠ 0` and `t 2 ≠ 0`, the data of `extension r t hr ht` are the linear
map

`v ↦ v + (v 2 / r 2) • (t-r)`.

The inverse data use the same formula with `r,t` interchanged. Both inverse
equations are proved from the existing complex field/module laws. The map
fixes every incident vector exactly, not just its projective class, and sends
`r` to `t`. `extension_exists` restates these guards geometrically as the two
auxiliary vectors lying off the number line.

`auxiliaryFrame r p q` is the literal six-atom assignment with frame points
`O,X,r,O+X+r` and original input vectors `p,q`. Its four frame points are in
general position whenever `r 2 ≠ 0`. Its specialization at `r=[0,0,1]` is
proved to be the original actual `ProjectiveArithmetic.frame` definition.
The fourth point remains a specified module sum: no claim derives a fourth
projective point from three rays alone.

For `p,q` on the number line, `auxiliaryFrame_transport` proves exact
pointwise transport of the six atoms. `auxiliary_equivalence_exists` supplies
this map; it has no additional argument assuming an `E` exists or preserves
the arithmetic operations.

`auxiliary_construction_independent` uses actual typed join/meet transport
and uniqueness, retaining recursive `Construction.Valid` for all nodes.
For the five concrete operation endpoints, return to the fixed number line
is obtained from the final meet in the literal addition, negation,
subtraction, multiplication and existing finite-power syntax. The target
nodes are proved valid and the actual source/target outputs are equivalent
under nonzero projective rescaling. Powers include every external natural
index, including zero; no new internal universal-induction claim is made.

## Exact retained domains and foundations

- Both auxiliary vectors must be transverse. These guards are precisely the
  denominators used by the constructed map and its explicit inverse.
- `p,q` are the same actual vectors on the number line. All original used
  incidence nodes must be nonzero via `Valid`; the theorem does not replace
  this by numerical truth or silently discharge operation domains.
- Completions have the specific vector calibration `O+X+r`. Arbitrary four
  projective rays or arbitrary unnormalized projective frame completions are
  not covered without a separate normalization theorem.
- The existing complex field, scalar division, module operations, linear
  maps, cross-product incidence, and Lean/Mathlib foundations remain. The
  coordinate change is constructed within this model; no field-from-datum,
  scalar-foundation elimination or empty-axiom claim is made.
- The equivalence need not preserve the signed Hermitian form. It concerns
  the full projective extension, not closure inside the noncompact ball,
  existence of an admitted state, or actual dynamical event covariance.

## Verification boundary

The source compiles with warnings treated as errors. Every compiled owned
declaration, including private/generated ones, is audited by both Lean's
axiom collector and the memoized full dependency collector. Seven required
and forbidden full dependency routes cover the two existence endpoints and
the five operation endpoints. Arithmetic coordinate/readout, carried model,
coefficient-semantic and quotient-interpretation shortcuts are excluded.
The measured axiom sets are recorded in the manifest rather than described
as foundational independence.

The physical private dependency copy comes from the frozen 99-source
baseline plus the separately verified canonical-ready `FrameCompletion`
artifact. No main source, cache, checker, ledger, documentation or staging
record is changed by this draft. Initial coercion/tuple-normalization and
audit-harness failures are preserved separately; the successful final proof
source is pinned by its hash.
