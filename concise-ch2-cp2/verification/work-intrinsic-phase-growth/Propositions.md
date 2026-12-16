# Proposition inventory for the concise copy

The [searchable index](Propositions.json) contains 7,182 distinct theorem declarations, including generated auxiliary proofs, from 40 saved audits. It also carries 970 supporting declarations from the newer reports. The [indexer](inventory.py) checks the headers of the original 3,772 signatures in order against the original axiom report and checks the file hashes of the audited sources. For the field and intrinsic developments it verifies unique names, axiom lists and source hashes against the separate checkpoints.

| Recorded axiom dependencies | Theorems |
| --- | ---: |
| Empty list | 4,464 |
| propext | 227 |
| propext and Quot.sound | 75 |
| propext, Quot.sound and Classical.choice | 2,416 |

The 2,718 nonempty lists all belong to the older concise audit. They remain visible even though none of those theorems occurs in the new archive. A theorem can have an empty axiom list and quantify over a field or assume the existence of a source. Read the signature to see those hypotheses.

## Coverage

Each row links to a saved report in the separate development. The last two columns count theorem names in common with the new proof archive and the narrower dependency closure of the main selection theorem. The kernel replay includes transitive dependencies outside this index. Its total of 10,005 proofs counts a different set. This inventory checks earlier reports against their sources. Only the proof archive in this package was replayed for this extension.

| Report | Theorems | With axioms | In archive | In selection proof |
| --- | ---: | ---: | ---: | ---: |
| [original concise copy](../concise-audit.json) | 3,772 | 2,718 | 0 | 0 |
| [field-witness](../work-field-witness/field-audit.json) | 527 | 0 | 486 | 141 |
| [contact-recovery/thermal](../work-intrinsic-contact-recovery/thermal/growth-audit.json) | 49 | 0 | 11 | 0 |
| [action-frame](../work-intrinsic-action-frame/action-audit.json) | 59 | 0 | 32 | 0 |
| [alignment](../work-intrinsic-alignment/alignment-audit.json) | 77 | 0 | 9 | 0 |
| [binary-motion](../work-intrinsic-binary-motion/binary-audit.json) | 30 | 0 | 22 | 0 |
| [centre](../work-intrinsic-centre/centre-audit.json) | 46 | 0 | 19 | 2 |
| [common-motion](../work-intrinsic-common-motion/common-audit.json) | 62 | 0 | 41 | 0 |
| [comparison-range](../work-intrinsic-comparison-range/range-audit.json) | 99 | 0 | 65 | 0 |
| [completion](../work-intrinsic-completion/completion-audit.json) | 70 | 0 | 22 | 12 |
| [contact-recovery](../work-intrinsic-contact-recovery/contact-audit.json) | 49 | 0 | 35 | 0 |
| [contacts](../work-intrinsic-contacts/contacts-audit.json) | 131 | 0 | 97 | 0 |
| [crossing](../work-intrinsic-crossing/crossing-audit.json) | 75 | 0 | 0 | 0 |
| [decision](../work-intrinsic-decision/decision-audit.json) | 80 | 0 | 6 | 0 |
| [design](../work-intrinsic-design/design-audit.json) | 98 | 0 | 88 | 75 |
| [driven-paths](../work-intrinsic-driven-paths/path-audit.json) | 49 | 0 | 18 | 0 |
| [edge-exchange](../work-intrinsic-edge-exchange/edge-audit.json) | 56 | 0 | 41 | 0 |
| [escape](../work-intrinsic-escape/escape-audit.json) | 127 | 0 | 28 | 0 |
| [extensions](../work-intrinsic-extensions/extend-audit.json) | 74 | 0 | 23 | 0 |
| [fibres](../work-intrinsic-fibres/fibres-audit.json) | 57 | 0 | 28 | 0 |
| [finite-centres](../work-intrinsic-finite-centres/finite-audit.json) | 19 | 0 | 7 | 0 |
| [marks](../work-intrinsic-marks/marks-audit.json) | 21 | 0 | 8 | 0 |
| [motion](../work-intrinsic-motion/motion-audit.json) | 66 | 0 | 32 | 0 |
| [orbits](../work-intrinsic-orbits/orbit-audit.json) | 88 | 0 | 28 | 0 |
| [ordered-tower](../work-intrinsic-ordered-tower/order-audit.json) | 200 | 0 | 187 | 0 |
| [probes](../work-intrinsic-probes/probes-audit.json) | 139 | 0 | 109 | 1 |
| [product-cycle](../work-intrinsic-product-cycle/cycle-audit.json) | 119 | 0 | 36 | 12 |
| [rank](../work-intrinsic-rank/rank-audit.json) | 73 | 0 | 47 | 15 |
| [readings](../work-intrinsic-readings/readings-audit.json) | 107 | 0 | 57 | 0 |
| [real-axis](../work-intrinsic-real-axis/axis-audit.json) | 44 | 0 | 29 | 0 |
| [reflection](../work-intrinsic-reflection/reflection-audit.json) | 81 | 0 | 15 | 1 |
| [reproduced-motion](../work-intrinsic-reproduced-motion/repeat-audit.json) | 77 | 0 | 40 | 0 |
| [retained-state](../work-intrinsic-retained-state/history-audit.json) | 60 | 0 | 42 | 0 |
| [return-energy](../work-intrinsic-return-energy/release-audit.json) | 70 | 0 | 18 | 0 |
| [six-phase](../work-intrinsic-six-phase/six-audit.json) | 61 | 0 | 44 | 14 |
| [survival](../work-intrinsic-survival/survival-audit.json) | 17 | 0 | 12 | 0 |
| [symmetries](../work-intrinsic-symmetries/symmetry-audit.json) | 65 | 0 | 53 | 0 |
| [symmetry-return](../work-intrinsic-symmetry-return/return-audit.json) | 69 | 0 | 24 | 0 |
| [temperature-return](../work-intrinsic-temperature-return/temperature-audit.json) | 82 | 0 | 61 | 0 |
| [phase-growth](growth-audit.json) | 137 | 0 | 137 | 75 |
| **Total** | **7,182** | **2,718** | **2,057** | **348** |

## Search the signatures

Run the following from the directory containing this index. The first command lists the main theorem and the second finds older declarations with a recorded axiom dependency. The last command verifies the index against the sibling audits.

~~~sh
python3 -B inventory.py cell_selection
python3 -B inventory.py --axioms Hermitian
python3 -B inventory.py --rebuild
~~~

The index covers the saved concise theorem list, the field witness audit, the intrinsic audits and the nested thermal audit. Unindexed experiments and other working copies are outside these counts. See the [mathematical assumptions](README.md#assumption-and-declaration-inventory) and the [local declaration index](Declarations.md).
