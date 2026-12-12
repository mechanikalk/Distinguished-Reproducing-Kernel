# Selection and the constructed scalar field

The prior project already selects complex dimension two for the stated comparison. `Concise.FourFamilySelection` supplies the specified real, quaternionic and octonionic exclusions. `Concise.ChartAdmission.complex_chart_admission_iff` handles both complex chart signs. In the original global proposal the unit anchor and the vanishing trace of the same pair generator define the candidate family. Its selection theorem is a proved certificate field of `Concise.Geometry.solution`.

The modules here compare this established result to the independently constructed Cauchy scalar field.

- `NativeSelectedReturn.selected_admitted_native` starts from one admitted state of the variable-dimensional global proposal. It derives dimension two and a unique native unit phase for that generator. It identifies the actual native return on every point, both carried and returned kernels, kernel invariance and every finite section expansion.
- `NativeSelectedSource` transports every original state to a generated native input. Admission is equivalent. The joint checker certificate identifies the entire output with the transported original successor.
- `NativeSelectedCoverage.stateEquivalence` and `native_event_iff` cover all generated native sources and all their relation events. The inverse map constructs finite original presentations, including for repeated row labels. The correspondence is uniform in the sign and any index type in `Type`.
- `NativeSelectedPhaseAdmission.frame_iff_actual_event` exhibits arbitrary unit phases and directions, with arbitrary original indexed content, prior production and the same exact successor. `phase_iff_axis_event` realizes every unit phase even at a fixed entering axis with fixed axis-section labels. This varies the input across the admitted domain. The phase is unique for each selected generator.
- `NativeSelectedFamily.transport_specified_iff` compares the native signed kernel and whole-state rule with the original geometric certificate. `exists_unique_specified` proves uniqueness among all native candidate families on generated admitted inputs. `specified_dual` recovers the opposite kernel by reciprocal reflection with totalized inversion.
- `NativeSelectedAgreement` verifies that the native definition of a specified family agrees by reduction with this comparison. The independently proved native successor is the image of the original one.
- `NativeSelectedHistory.native_history_iff` identifies the entire native history with a unique history in the original solution, at every state and returned kernel.

These comparison modules use Mathlib, Drk, the inherited checker, and the earlier full complex readout. They retain the original family definitions and finite section spaces. They do not show that arbitrary abstract partial actions fall into this comparison, or that the entire selection proof is itself stored as an accepted execution packet. The geometric certificate and a checked packet are distinct notions of membership.

Run `python3 build_legacy.py <source.lean>` from this directory for a strict build of one module against the recorded imports. The parent directory handles the combined inventory.
