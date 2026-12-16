# Proposition inventory

The [indexer](inventory.py) joins 42 saved reports with 7,343 distinct theorem names and 983 supporting declarations. It reads the [prior index](../work-intrinsic-phase-growth/Propositions.json), the [modulus report](../work-intrinsic-modulus/modulus-audit.json) and the [new audit](script-audit.json) in memory. The reports include generated proofs.

| Axioms in the saved reports | Theorems |
| --- | ---: |
| None | 4,625 |
| propext | 227 |
| Quot.sound, propext | 75 |
| Classical.choice, Quot.sound, propext | 2,416 |

All 2,718 entries with axiom dependencies lie outside the new replay. An empty list permits hypotheses in a theorem statement. For example, a proof of an implication from a return law does not supply an instance of that law.

The replay covers 10,155 proofs, including 2,198 from this inventory. The remaining proof dependencies include internal lemmas and earlier modules without an indexed audit. The last columns count the indexed proofs used by [script_roots](ScriptRoots.lean) and [paired_squares](TurnAdjoint.lean).

| Report | Theorems | With axioms | Replayed | Used by script_roots | Used by paired_squares |
| --- | ---: | ---: | ---: | ---: | ---: |
| [original concise copy](../concise-audit.json) | 3,772 | 2,718 | 0 | 0 | 0 |
| [work-field-witness](../work-field-witness/field-audit.json) | 527 | 0 | 486 | 0 | 0 |
| [contact-recovery/thermal](../work-intrinsic-contact-recovery/thermal/growth-audit.json) | 49 | 0 | 11 | 0 | 2 |
| [action-frame](../work-intrinsic-action-frame/action-audit.json) | 59 | 0 | 32 | 4 | 4 |
| [alignment](../work-intrinsic-alignment/alignment-audit.json) | 77 | 0 | 11 | 0 | 0 |
| [binary-motion](../work-intrinsic-binary-motion/binary-audit.json) | 30 | 0 | 22 | 0 | 0 |
| [centre](../work-intrinsic-centre/centre-audit.json) | 46 | 0 | 18 | 0 | 15 |
| [common-motion](../work-intrinsic-common-motion/common-audit.json) | 62 | 0 | 45 | 7 | 7 |
| [comparison-range](../work-intrinsic-comparison-range/range-audit.json) | 99 | 0 | 67 | 0 | 21 |
| [completion](../work-intrinsic-completion/completion-audit.json) | 70 | 0 | 18 | 0 | 0 |
| [contact-recovery](../work-intrinsic-contact-recovery/contact-audit.json) | 49 | 0 | 35 | 0 | 0 |
| [contacts](../work-intrinsic-contacts/contacts-audit.json) | 131 | 0 | 104 | 19 | 19 |
| [crossing](../work-intrinsic-crossing/crossing-audit.json) | 75 | 0 | 0 | 0 | 0 |
| [decision](../work-intrinsic-decision/decision-audit.json) | 80 | 0 | 10 | 0 | 0 |
| [design](../work-intrinsic-design/design-audit.json) | 98 | 0 | 88 | 0 | 0 |
| [driven-paths](../work-intrinsic-driven-paths/path-audit.json) | 49 | 0 | 18 | 3 | 3 |
| [edge-exchange](../work-intrinsic-edge-exchange/edge-audit.json) | 56 | 0 | 41 | 10 | 10 |
| [escape](../work-intrinsic-escape/escape-audit.json) | 127 | 0 | 14 | 1 | 1 |
| [extensions](../work-intrinsic-extensions/extend-audit.json) | 74 | 0 | 30 | 2 | 2 |
| [fibres](../work-intrinsic-fibres/fibres-audit.json) | 57 | 0 | 28 | 6 | 6 |
| [finite-centres](../work-intrinsic-finite-centres/finite-audit.json) | 19 | 0 | 7 | 0 | 0 |
| [marks](../work-intrinsic-marks/marks-audit.json) | 21 | 0 | 8 | 2 | 2 |
| [motion](../work-intrinsic-motion/motion-audit.json) | 66 | 0 | 32 | 20 | 20 |
| [orbits](../work-intrinsic-orbits/orbit-audit.json) | 88 | 0 | 31 | 0 | 0 |
| [ordered-tower](../work-intrinsic-ordered-tower/order-audit.json) | 200 | 0 | 187 | 0 | 0 |
| [probes](../work-intrinsic-probes/probes-audit.json) | 139 | 0 | 113 | 0 | 0 |
| [product-cycle](../work-intrinsic-product-cycle/cycle-audit.json) | 119 | 0 | 61 | 0 | 25 |
| [rank](../work-intrinsic-rank/rank-audit.json) | 73 | 0 | 30 | 1 | 1 |
| [readings](../work-intrinsic-readings/readings-audit.json) | 107 | 0 | 57 | 3 | 3 |
| [real-axis](../work-intrinsic-real-axis/axis-audit.json) | 44 | 0 | 29 | 1 | 1 |
| [reflection](../work-intrinsic-reflection/reflection-audit.json) | 81 | 0 | 13 | 0 | 0 |
| [reproduced-motion](../work-intrinsic-reproduced-motion/repeat-audit.json) | 77 | 0 | 51 | 30 | 31 |
| [retained-state](../work-intrinsic-retained-state/history-audit.json) | 60 | 0 | 42 | 0 | 0 |
| [return-energy](../work-intrinsic-return-energy/release-audit.json) | 70 | 0 | 32 | 0 | 2 |
| [six-phase](../work-intrinsic-six-phase/six-audit.json) | 61 | 0 | 16 | 0 | 0 |
| [survival](../work-intrinsic-survival/survival-audit.json) | 17 | 0 | 12 | 0 | 0 |
| [symmetries](../work-intrinsic-symmetries/symmetry-audit.json) | 65 | 0 | 53 | 0 | 0 |
| [symmetry-return](../work-intrinsic-symmetry-return/return-audit.json) | 69 | 0 | 24 | 0 | 0 |
| [temperature-return](../work-intrinsic-temperature-return/temperature-audit.json) | 82 | 0 | 61 | 0 | 6 |
| [phase-growth](../work-intrinsic-phase-growth/growth-audit.json) | 137 | 0 | 100 | 0 | 0 |
| [modulus](../work-intrinsic-modulus/modulus-audit.json) | 75 | 0 | 75 | 0 | 8 |
| [script-limits](../work-intrinsic-script-limits/script-audit.json) | 86 | 0 | 86 | 54 | 64 |

See the [original audit by namespace](Axioms.md) for the remaining axiom dependencies.
