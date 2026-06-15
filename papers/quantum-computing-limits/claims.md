# Claim Table: Quantum Computing Limits

Source TeX: `tex/main.tex`  
Review PDF: `pdf/quantum_computing_limits.pdf`

Paper: Karl J. Kreder III, "Geometric Limits of Quantum Information: Decoherence, Shear Saturation, and Phase Aliasing under Exact FPL Closure", working manuscript.

## Role In The FPL Graph

This paper applies the exact-representative FPL/DRK closure program to the physical realizability of large coherent quantum computations. It imports the finite `CH^2` local-frame structure and the compact finite closure symmetry

```text
S(U(3) x U(2)) ~= (SU(3) x SU(2) x U(1)) / Z_6
```

from the finite-closure-symmetry paper, then treats entanglement as a shared scalar normalization channel. Its main output is a pair of conditional capacity bounds:

- a Planck-shear hardware bound on fully closure-coupled local frames;
- a finite phase-address bound producing topological phase collisions when an ideal algorithm requires more coherent phase addresses than the local frame can distinguish.

The manuscript keeps a firewall around the strongest claim: the cryptographic conclusion is a conditional physical-admissibility result inside exact FPL closure, not a theorem of ordinary Hilbert-space quantum mechanics alone.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| QCL.1 | Exact representative-level closure rejects independent scalar drift among sectors of one closed physical datum. | Imports FPL closure firewall | `ExactRepresentativeClosure` | Maintained-kernel closure |
| QCL.2 | The finite local frame on the selected `CH^2` branch has compact closure symmetry `S(U(3) x U(2))`. | Imports determinant-locked scalar channel | `FiniteClosureSymmetry` | Finite closure symmetry CH2 |
| QCL.3 | Entangled closure blocks share one 0th-order scalar normalization channel. | Reinterprets entanglement in closure terms | `ClosureCoupledBlock`, `ScalarEntanglement` | Shared determinant normalization |
| QCL.4 | Non-faithful preserved hardware quotients cannot be corrected by recovery maps depending only on preserved quotient data. | Basic no-recovery lemma | `noRecovery_of_nonFaithfulQuotient` | Preserved quotient / logical faithfulness |
| QCL.5 | Pairwise closure load satisfies `L_N >= N(N-1) eps0 / 2` when every coupled pair has load at least `eps0`. | Counting lemma for shear bound | `pairLoad_lower_bound` | Finite sums over coupled frames |
| QCL.6 | Planck-shear admissibility gives `N <= (1 + sqrt(1 + 8 M_P / eps0)) / 2`. | Hardware capacity theorem | `hardwareBound_of_pairLoad` | QCL.5 plus Planck-shear assumption |
| QCL.7 | Finite determinant quotient gives phase capacity `Omega(eps0) ~= (M_P / eps0) / 6`. | Software capacity definition | `phaseCapacity` | `Z_6` determinant quotient |
| QCL.8 | If an ideal computation requires `2^b` distinct coherent phase addresses but `Omega(eps0) < 2^b`, the physical realization is non-injective. | Topological phase collision theorem | `phaseCollision_of_card_lt` | Finite cardinality and quotient maps |
| QCL.9 | If collided phase addresses require distinct ideal continuations, no quotient-only recovery can restore the ideal computation. | Links phase collision to decoherence | `noRecovery_of_phaseCollision` | QCL.4 and QCL.8 |
| QCL.10 | A 256-bit phase-address benchmark requires `eps0 <= M_P / (6 * 2^256) ~= 1.8e-50 eV`. | Cryptographic scale estimate | `requiredLoadForBits` plus numeric audit | QCL.7 |

## Calibration Assumptions

- The Planck-shear threshold is treated as a physical calibration principle, not yet a Lean theorem.
- `eps0` denotes effective closure load of the physical local frame, not necessarily the spectroscopic transition energy of a logical qubit.
- The Shor-type conclusion assumes the target implementation requires at least 256 coherent phase-address bits in one closure-coupled phase-estimation block.

## Open Formalization Problems

- Build the canonical `Drk.Papers.QuantumComputingLimits` namespace.
- Connect `LogicalFaithfulness` to existing preserved-quotient machinery.
- Formalize the finite phase-address theorem as a finite-cardinality result without importing unnecessary physical numerics.
- Add a small numeric audit file for Planck-energy and phase-depth estimates.
- Decide whether the Planck-shear threshold should live in this paper or in a shared response/metric-load module.
