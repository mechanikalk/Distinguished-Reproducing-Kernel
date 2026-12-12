# Projective unit calibration — future-only scope

This draft replaces the supplied normalized vector fourth point in the explicit completion family by projective incidence data. The ambient carrier remains `H = Fin 3 → ℂ`, with its existing complex field, vector space, fixed origin `O`, direction `X`, number line, and calibrated unit `I = O + X`.

`Calibrated y s` requires both auxiliary representatives to be off the number line, their cross-product join to be nonzero, and the fixed unit representative to lie on that join. Both auxiliary representatives may be independently rescaled by arbitrary nonzero complex scalars: `calibrated_iff_of_equivalent` proves the predicate is unchanged.

The proof derives `s = μ I + λ y`, with `λ = s₂ / y₂` and `μ = s₀ − λ y₀` both nonzero. It therefore derives representatives `r = (λ/μ) y` and `μ⁻¹ s = I + r`. For two such projectively calibrated completions, the already constructed explicit linear extension between the normalized transverse auxiliary vectors supplies the required map. No map or normalized vector-sum representative is an input to `calibrated_equivalence_exists`.

`construction_independent` applies actual typed join/meet transport, preserving every node's nondegeneracy and the same number-line inputs. It requires original recursive `Valid` and number-line incidence of the output. Addition, negation, subtraction, multiplication and all external Nat-indexed finite powers discharge the output-incidence condition using their actual final meet. They retain original `Valid`, and prove target `Valid` plus projective equality of outputs. This does not assert validity for arbitrary uncalibrated point data, or identify arbitrary frames without a fixed calibrated number line.

The operations are the unchanged literal construction trees. The coordinate algebra here only derives frame normalization and a linear map. Required/forbidden audits exclude arithmetic-coordinate/readout correctness shortcuts, coefficient certificate shortcuts and the previous operation-independence wrappers. This is an external Lean proof in the existing complex projective model; no scalar-field reconstruction, foundational axiom elimination, unitary isometry, hyperbolic-ball closure, or internal geometric `ProofMember` certificate is claimed.

This package is separate future work. It is not part of the current 106-source checkpoint, staging count, source ledger or canonical module cohort.
