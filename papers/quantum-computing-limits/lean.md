# Lean Map: Quantum Computing Limits

No canonical Lean modules exist yet for this working paper. A likely future namespace is:

`Drk.Papers.QuantumComputingLimits`

## Proposed Modules

- `Drk.Papers.QuantumComputingLimits.Closure`
  - exact representative closure interface;
  - closed local frame data;
  - imported finite scalar normalization constraint.

- `Drk.Papers.QuantumComputingLimits.Logical`
  - logical sectors;
  - ideal circuit phase-address sets;
  - logical continuations and logical faithfulness.

- `Drk.Papers.QuantumComputingLimits.Hardware`
  - hardware composite sectors;
  - preserved hardware quotient;
  - recovery maps depending only on preserved quotient data.

- `Drk.Papers.QuantumComputingLimits.Entanglement`
  - closure-coupled `N`-frame blocks;
  - shared scalar normalization channel;
  - scalar-entanglement definitions.

- `Drk.Papers.QuantumComputingLimits.Shear`
  - pairwise closure load;
  - lower bound `sum_{i<j} eps_ij >= N(N-1) eps0 / 2`;
  - hardware bound from a Planck-shear admissibility hypothesis.

- `Drk.Papers.QuantumComputingLimits.PhaseCapacity`
  - phase capacity `Omega`;
  - bit depth `Hmax`;
  - topological phase collision as non-injectivity.

- `Drk.Papers.QuantumComputingLimits.Cryptography`
  - `b`-bit phase-demand interface;
  - required load inequality `eps0 <= M_P / (6 * 2^b)`;
  - theorem target for the 256-bit phase-address benchmark.

## Shared Dependencies

- `Drk.Papers.FiniteClosureSymmetryCH2`
  - rank-three carrier;
  - rank-two local frame;
  - determinant-locked `S(U(3) x U(2))`;
  - `Z_6` quotient.

- Preserved quotient and quotient-pushforward machinery from the effective non-unitary and measurement papers.

- Response calculus modules for interpreting radial closure load and future Planck-shear calibration.

## First Lean Targets

1. Define a finite `PhaseAddress` type and physical representative map.
2. Prove `phaseCollision_of_card_lt`:

   ```lean
   theorem phaseCollision_of_card_lt
       (r : IdealPhase -> PhysPhase)
       (hcard : Fintype.card PhysPhase < Fintype.card IdealPhase) :
       Not (Function.Injective r)
   ```

3. Define logical continuations and prove the quotient-only no-recovery lemma.
4. Formalize the pair-load algebra using finite sums over unordered pairs.
5. Keep all physical constants and numeric estimates outside the first proof pass.
