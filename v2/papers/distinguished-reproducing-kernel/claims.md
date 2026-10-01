# DRK claim intake

Exact kernel return retains K while allowing the whole state to evolve.
Neither `Σ′ = Σ` nor `Σ′ ≠ Σ` is a general premise; both endpoints must
remain admitted and properly carry K. See the [state-return audit](../../docs/kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit).

Source: September 11, 2026 proposed revision. Status describes v2 only.

| ID | Source locator | Claim / obligation | Status |
| --- | --- | --- | --- |
| DRK-001 | §2; §3 Joint closure proposal | Joint kernel/operator/state generation and proper carriage | Open realization; structural interface only |
| DRK-002 | §3 Admissibility over the maintained kernel | Technical value, proper carriage, admitted predecessor under the same action | Definition implemented |
| DRK-003 | §3 Reproductive closure | An admitted input returns K and an admitted successor, which may differ from the input; a branch is nonempty and continues | Definition implemented |
| DRK-004 | §3 Prior and further closure | Arbitrary finite predecessor and successor chains through an admitted state | Proved-conditional on the interface and branch |
| DRK-005 | §4 Unabsorbed kernel drift | A different returned kernel cannot be the exact pair | Proved-conditional; linear/scalar specialization still open |
| DRK-006 | §4 State nondegeneracy | Output without proper carriage fails the event | Proved-conditional on the carriage relation. Meaning: K exists as a proper substructure inside each state; a structural realization must implement that meaning |
| DRK-007 | §4 Kernel agreement does not establish reproduction | Given admitted input and exact pair, reproduction iff output admitted | Proved-conditional |
| DRK-008 | §5 Stable analytic closure value; Presentation obstruction | Fixed normalized presentations have one common limit; disagreement/nonconvergence obstructs realization | Proved-conditional in `Analytic.lean`; family/action correspondence explicit; concrete generated construction and convergence remain open |
| DRK-009 | §6 Finite nonzero sections and positive diagonal | Positive Hilbert realization gives nonzero section iff positive diagonal | Open |
| DRK-010 | §6 Normalization and comparison bound | Unit diagonal, overlap modulus ≤1, local nonvanishing | Open |
| DRK-011 | §7 Phase–contrast relation | dS = −dᶜD + ½dᶜΦ for the raw holomorphic section | Open |
| DRK-012 | §7 Normalized metric identity | Mixed comparison Hessian equals half the kernel Hessian | Open |
| DRK-013 | §7 Semipositive kernel geometry | Semipositivity; Kähler metric only with nondegeneracy | Open |
| DRK-A01 | C4 construction follow-up | Positive K admits an integrable counting-measure representation on Hilbert-basis indices, independent of basis | Proved in `KernelRepresentation.lean`, using H_K constructed from K; no supplied J; identification with the whole-state action remains open |
| DRK-A02 | Audit of the point-integral inference | A positive kernel need not reproduce by scalar-weighted integration over its original point set | Concrete positive 2×2 matrix obstruction proved; an RKHS inference test, not a DRK counterexample |
| DRK-A03 | Author clarification: same metric and measure over reproduction | With fixed measure and scalar kernel pairing, two nonzero scalar representatives K and cK cannot both reproduce unless c=1 | Proved in `FixedMeasure.lean`; metric preservation from exact K return is written at the manuscript-formula level. Full whole-state and measure-generation bridges remain open |
| DRK-A04 | Joint response investigation in the §6 positive complex representation | Nonzero K supplies a nonzero section-phase derivative ik and real phase line of rank one | Proved in `PhaseResponse.lean`, including the H_K construction and isometry equivariance. Identification with the action's boundary response remains open |
| DRK-A05 | Exact return and K-generated norm | A continuous complex-linear transport returning the Gram kernel preserves the entire H_K inner product and norm | Proved in `KernelTransport.lean` via dense kernel sections, without a supplied isometry. Identification with whole-state response and the geometric metric remains open |
| DRK-A06 | Whole-state response follow-up; C1/C2/C4 | Compute the response from the same partial action; identify the pair derivative and analytic formulas | Proved in `WholeStateResponse.lean` for differentiable local realizations. A specified joint Gram action derives its actual response norm preservation from a reproductive transition. Intrinsic construction, admitted boundary/phase identification and single-channel selection remain open |
| DRK-A07 | Author's stationary-return proposal in the joint C5–C7 argument | Exact return gives zero first variation and balances the two contributions of a verified joint formula; connected-chart converse | Proved in `ReturnBalance.lean`, including a zero-gradient scalar readout. Converse needs stationarity everywhere, connected open chart, exact anchor, and renewed admission for a structural branch. No full C5–C7 derivation or native Euler identity is asserted |

The [C4–C6 derivation attempt](../no-free-parameters/c4-c6-derivation.md) also
checks integral reproduction in an isometric L² representation of the
kernel-generated RKHS. It does not construct that representation or the
whole-state action. No existence, intrinsic-generation or CH²-selection claim
follows merely because these conditional implications compile.
