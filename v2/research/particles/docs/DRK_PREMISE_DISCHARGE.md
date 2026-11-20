# October 23 construction bridge and concrete premise discharge

Date: 2026-10-27. This milestone connects existing proofs and calculates
certificates on their actual carriers. It adds no axioms, placeholder proofs,
physical particle table, or independent mode-compatibility conditions.

## Source and scope

The authoritative DRK input is the clean reduced October 23 snapshot in
`output/lean-reduced/2026-10-23-fixed-point-law/source`. All 39 bundled DRK
modules are byte-identical to that snapshot. Sixteen dependency modules were
added for constructed selection, generator identification, and compact
recursive closure. The complete 54-module baseline hash reference is retained
in [drk-oct23-baseline.json](../sources/drk-oct23-baseline.json).

Five byte-preserved Hilbert–Pólya modules add the existing actual radial
response-jet connection, bringing that extension slice to 16 modules. The
package has 55 vendor modules and no path dependency on either upstream tree.
Per-file origins and hashes are recorded in [provenance](../sources/provenance.json).
The manuscript hash recorded by the reduced snapshot is kept distinct from
later manuscript revisions; it is not silently replaced with the live hash.

The source's arbitrary-dimension selection theorem ranges over its specified
kernel-and-return family with unit-anchor and trace conditions. The bridge
preserves that statement. For an actual admitted particle state it supplies
those certificates, proves equality to the same family constructor, and
recovers the already carried phase and retained return. This is not a claim
that the weakest abstract closure interface alone selects every family.

## Connected derivations

| Module | Actual object and result |
| --- | --- |
| [DRKConstructionBridge](../Particles/DRKConstructionBridge.lean) | Identical family proposal, actual predecessor/output, generated full pair span, unique recovered phase, retained generator, cubic kernel, finite section evaluations, unitary/trace/quadratic/determinant certificates, and unique compact history. |
| [RadialSelection](../Particles/RadialSelection.lean) | Carrier is `range radialMatrix.mulVecLin`. Its dimension is three. The restriction's characteristic polynomial is `(X-3)(X-8)(X-15)`; its roots are positive and simple, and each eigenspace is one dimensional. Its positive metric is the restriction of the existing rank metric. |
| [RadialResponseBridge](../Particles/RadialResponseBridge.lean) | Injective map from that same range into the existing first-order response carrier. The actual generator intertwines with the restricted compact rate, and each full normalized jet is identified. Rates are `1,3/2,2`; response labels are `3/2,2,5/2`. |
| [KernelDepthReadout](../Particles/KernelDepthReadout.lean) | On `z(r)=(tanh(r/2),0)`, proves in-ball membership and `K_false,3(z(r),z(r)) = massWeight(r)^2`. The positive square root equals the existing exponential depth expression. The origin value is one. No free `m0` or physical mass rule is introduced. |
| [ConcretePremiseDischarge](../Particles/ConcretePremiseDischarge.lean) | Typed determinant lock, generated sixth-root witnesses, actual determinant-ratio reference, selected seed/phase certificates, concrete irreducibility/nontriviality applications, and invariant origin evaluation vanishing on each positive-degree section block. |

The deleted radial vector is `(1,1,1,1)` in projection-symbol coordinates: its
synthesized jet is the constant function one. It is **not** the degree-zero
projection by itself. The latter has a nonzero radial response. Likewise the
radial restriction is not the nine-dimensional section quotient by constants.

The compact rate has four positive eigenvalues `1/2,1,3/2,2` on its full radial
carrier. The Casimir has one zero and three positive eigenvalues. The calculated
baseline-subtracted rate vanishes precisely at zero Casimir. None of these
statements names a physical mass or selects three matter generations.

Here the radial operator is the explicitly defined `ResponseJet.bandCasimir`
acting on the actual kernel-derived symbol jets, as identified by
`NativeRadialSymbol.radialCasimir_matrix`. Deriving that differential expression
from the kernel metric and its geometric Laplacian is not yet a Lean theorem
in this package. The upstream analytic calculation is not imported as a proof
or a new premise. The positive compact response graph is likewise an explicit
identified graph; the scalar Casimir equation alone permits both signs.

## Every questioned premise, in order

“Discharged” below always means at the identified concrete application.
Generic theorems retain conditions needed to be true for arbitrary inputs.

| Original item | Current disposition |
| --- | --- |
| `GenerationAudit.hscale` | `RadialSelection.three_positive_roots` supplies the calculated monic scale `1`, proving it nonzero. |
| `GenerationAudit.hN` | `positiveRadial_charpoly`, `characteristic_eq`, and `characteristic_is_actual` identify the determinant of the actual restriction; its cubic is not assumed. Equality with a different physical lock function remains unproved. |
| `GenerationAudit.hab,hac,hbc` | The actual restriction has the explicitly calculated distinct values `3,8,15`, proved positive and simple. No root-separation input is requested. |
| `GenerationAudit.ha,hb,hc` | The concrete root certificate proves `P(x) := 0<x` for every root. An unspecified physical admissibility predicate is not substituted for this spectral predicate. |
| `DepthLaw.hm` | No normalization premise is needed for the actual kernel readout: positivity and normalization follow from the formula and its kernel identity. Positivity of an arbitrary independent `m0` cannot be inferred; the generic normalized-mass lemma remains conditional and is unused by this bridge. |
| `ResponseAlgebra.hc,hd` in `phaseSchur_strict` | Still generic, unused conditions on a supplied scalar expression. The current source map does not identify the paper's `c2,omega2,lambda` with a specific Schur block of these actual operators. A coupling norm and invertible denominator must be derived on that same block before application. |
| `ResponseAlgebra.hw,hm,hc` in `mixed_no_zero` | Same unresolved block identification. The new positive radial spectrum is not silently assigned to these differently named parameters. |
| `reflection_swaps_null.h` | A test that the supplied vector is on one displayed null line. The equality transports under negation; no compact-dual continuation has been identified with that real reflection. |
| `ParityAudit.ha` | No source theorem identifies an actual nonzero splitting parameter and the thresholds `base±a`. Retained as an unused conditional calculation. |
| `ColorCasimir.h` | The polynomial bound concerns nonzero natural labels. Concrete color representations exist, but the operator/normalization correspondence to this polynomial and the paper's threshold is not supplied by merely choosing labels. No new label premise is used in the matter construction. |
| `DeterminantLock.hz,hA,hB` | `special_unitary_determinant_lock` derives them from the existing circle and special-unitary factors. The existing quotient proof already computes their exact kernel. |
| `central_kernel_witness.hz` | `generated_central_kernel_witness` supplies the sixth-root equation for every power of the already constructed primitive sixth root. |
| `kernel_phase_sixth_root.hA,h` | Determinant one is supplied by the typed group; kernel membership is the property being characterized by the existing `mem_cover_kernel`, not an extra mode premise. |
| `Foundation.hc,ht,hq` | Scalar `-1` is nonzero. Trace is calculated from the companion. Quadratic and unitarity also follow from the actual evaluated output via `actual_return_certificates`. The redundant trace input to the generic dimension upper bound was removed in the preceding milestone. |
| `ScalarDescent.hirr,hnontrivial` | Discharged for every actual positive-degree block, the color fundamental, and the comparison fundamental. Concrete `*_invariant_scalar_iff` theorems need neither input. |
| `ScalarDescent.hinv` | `sectionOrigin_invariant` proves invariance for a specified retained-section evaluation; `positiveBlockOrigin_zero` proves its restriction vanishes without requesting invariance. This is not a theorem about an unidentified physical boundary functional. The constant section evaluates to one on the full reducible carrier. |
| `DeterminantComparison.hv` | The actual retained full-frame/frame determinant ratio is calculated to be one. `fixes_actual_comparison_iff` supplies nonzeroness from that result, rather than choosing a free comparison scalar. |
| `TensorCharge.HasCentralWeights` | Already derived by `color_weights`, `frame_weights`, and `bifundamental_weights`, then passed to descent. These generic weights are not assumed of an unspecified representation. |
| `ModePhaseMatrices.hU,hD` | Already supplied by the explicit eigenbasis and permutation unitarity/determinant calculations. No unproved matrix membership is imported. |
| `ModeMatrixCoefficients.hX` | `selected_component_nonzero` supplies the nonzero witness for every selected phase seed. Existing rectangular seed witnesses also remain calculated. |
| `PhaseMatterObstruction.hz,hw,hzw` | Selected-phase wrappers supply all arithmetic facts. Distinct indices and proposed equivariance remain the property being tested. The frozen-sector intertwiner test and original-Matter single-character embedding test retain their stated representation/readout scope; neither is a universal obstruction to DRK realizations. |
| `PhaseMatterObstruction.z*z=-1` | Existing imaginary-phase witnesses calculate this at `±i`. It is false at `-1`; no proof is claimed for that value and no three-way frozen-frame witness is added. |

## Verification and remaining work

`scripts/check.py` checks the standalone build, all local axiom dependencies,
the complete compiled premise inventory, source hashes, and the October 23
membership/hash of every bundled DRK module. A regression guard in
[premise-endpoints.json](../sources/premise-endpoints.json) requires the selected
concrete certificate endpoints to have no top-level proposition arguments.
That syntactic guard complements this source review: it does not erase the
original admitted subtype, group carrier, or conditions within a theorem's
conclusion. The generated [last-run report](../verification/last-run.json)
contains the current results and counts.

The deeper regression guard in
[proof-dependency-policy.json](../sources/proof-dependency-policy.json) checks
actual local type/body references for source-to-claim bundles, not module
imports. It excludes the unbridged response, parity, Casimir and texture
calculations from those bundles, while allowing the reviewed discharged cubic,
determinant, central-weight, response-uniqueness and scalar-descent applications.
It also checks their caller sets and the reviewed source hashes. The
[inherited-domain review](INHERITED_DOMAIN_CONTRACTS.md) records conditions in
subtypes, group objects and definitions that a top-level binder test cannot see.
These checks preserve a reviewed boundary; they do not automatically certify
physical correspondence or turn every generic conditional lemma unconditional.

The next unresolved mathematical applications are the paper's actual Schur
block/coupling, threshold split, normalized representation Casimir, and intended
boundary readout. Their correspondence must be proved before the generic
conditional lemmas can yield paper-level claims. Physical mass, spin, species,
chirality and generation selection remain separate identifications. Their
absence here is not a no-go theorem about the full construction.
