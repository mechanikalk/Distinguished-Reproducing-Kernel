# Lean Map: The First Arithmetic Shadow of Exact Closure

Canonical Lean modules for this paper may eventually live under:

- `Drk.Papers.FirstArithmeticShadow`
- `Drk.Papers.FirstArithmeticShadow.Basic`
- `Drk.Papers.FirstArithmeticShadow.ClosureNumerals`
- `Drk.Papers.FirstArithmeticShadow.Interpretation`

## Existing Source Modules

The note should import FPL source data rather than reprove it:

- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.NoFreeParameters.Basic`
- `Drk.Papers.NoFreeParameters.Channels`
- `Drk.Papers.NoFreeParameters.Dimension`

Important existing theorem targets include:

- `BoundaryResponseExhaustionData.complexDimension_sub_one_eq_one`
- `ExteriorAbsorptionData.complexDimension_sub_one_eq_one`
- `ExteriorAbsorptionData.complexDimension_eq_two`
- `SelectionFromLadderData.selectedComplexDimension_eq_two`
- `dimension_forcing`
- `SingleChannelExteriorAbsorption.complexDimension_eq_two`
- `CanonicalCH2NormalizationData.realDimension_eq_four`

## Prospective Objects

- `ImportedFPLDimensionChain`: wrapper around the FPL outputs needed by this
  interpretive note.
- `ClosureNumeralRole`: inductive or structure tags for `core`, `response`,
  and `closedTwo`.
- `ClosureNumeralInterpretation`: structure containing:
  - `one_core`;
  - `one_resp`;
  - `two_cl`;
  - the imported equality `n - 1 = 1`;
  - the imported equality `n = 2`;
  - a role-forgetting map into ordinary natural numerals.
- `ClosureAdd`: optional symbolic operation for role-level closure composition.
- `RoleForgetting`: map from role-distinct closure numerals to ordinary
  numerals.

## Prospective Theorems

- `imported_fpl_dimension_chain`
- `closureNumeral_core_is_locked_direction`
- `closureNumeral_response_is_residue_line`
- `closureNumeral_closedTwo_is_forced_dimension`
- `first_arithmetic_shadow`
- `role_forgetting_one_plus_one_eq_two`
- `no_alternative_first_arithmetic_output`
- `four_real_dimensions_from_shadow_source`
- `same_source_two_readings`

## Formalization Path

1. Import `Drk.Papers.NoFreeParameters.Dimension` and the channel/exterior
   absorption data.
2. Define an interpretive wrapper around an FPL datum that already contains
   `complexDimension_sub_one_eq_one` and `complexDimension_eq_two`.
3. Define role labels for:
   - locked core direction;
   - residue-line response;
   - closed two-dimension output.
4. State `first_arithmetic_shadow` as an interpretation theorem:
   from the imported FPL wrapper, the role-level closure composition has the
   closed-two output.
5. State `role_forgetting_one_plus_one_eq_two` as the ordinary numeral shadow.
6. Prove `no_alternative_first_arithmetic_output` using non-projectivity and
   response exhaustion fields if those fields are exposed; otherwise keep it
   as a proposition-level wrapper.
7. Reuse the existing real-dimension-four theorem for the geometric reading.
8. Prove `same_source_two_readings` as a bundled corollary.

## Guardrails

- Do not make ordinary Nat addition the source of the interpretation.  It is
  allowed only after the role labels have been forgotten.
- Keep the FPL source theorem upstream.  This module should depend on FPL, not
  the other way around.
- Keep `one_core` and `one_resp` role-distinct.  They are both read as
  ordinary `1` only under `RoleForgetting`.
- Avoid claiming a full derivation of arithmetic.  The module formalizes only
  the first arithmetic shadow of the FPL dimension-forcing chain.
