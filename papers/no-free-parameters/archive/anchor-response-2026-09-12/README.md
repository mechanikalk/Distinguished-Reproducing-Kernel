# No Free Parameters: The Fixed Point Law

The current working manuscript is the **40-page anchor-response extension**, dated September 12, 2026. It reconstructs the complete two-section response, derives canonical anchor transport, and calculates its curvature and implications for candidate state domains.

| Version | Reading copy | Editable source |
| --- | --- | --- |
| Current: complete response packet, anchor transport and curvature | [PDF](pdf/no-free-parameters-hybrid.pdf) | [Main TeX](tex/no-free-parameters-hybrid.tex) and eight included files in `tex/` |
| Preserved: 35-page paired-response extension | [PDF](archive/paired-response-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/paired-response-2026-09-12/README.md) |
| Preserved: 30-page section-state extension | [PDF](archive/section-state-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/section-state-2026-09-12/README.md) |
| Preserved: 25-page operator extension | [PDF](archive/operator-extension-2026-09-11/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/operator-extension-2026-09-11/README.md) |
| Preserved: 14-page geometry and kernel version | [PDF](pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](archive/geometry-kernel-2026-09-11/README.md) |
| Previous repository version | [Archived PDF](archive/pre-manuscript-sync-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Archived TeX](archive/pre-manuscript-sync-2026-09-12/tex/no-free-parameters-hybrid.tex) |

Section 15 reconstructs every regular coherent pair from its actual anchor section, complex overlap and relative unit direction. An invertible ten-component response packet retains both endpoint motions and section phases. Canonical transport of the anchor preserves the contact-fiber return; its curvature couples anchor motion to common section phase and the entire contact response. A smooth domain permitting all this transport must contain the eight-dimensional fixed-overlap directions. That transport condition remains a condition to assess under the joint datum, not an additional axiom. See [revision notes](REVISION_NOTES.md) and [verification](VERIFICATION.md).

From this folder, run `make pdf`. From the repository root, `make pdf` builds the same current manuscript. Build intermediates go in `.build/` by default; the reading copy goes in `pdf/`. Exact checks and saved results are in `verification/`.

The preserved 14-, 25-, 30- and 35-page snapshots have independent build recipes. Snapshot documentation retains its historical context; use the table above for current locations. The 25-, 30- and 35-page archives include hash manifests.

[All integrated manuscript versions](../../docs/updated-manuscripts-2026-09-12.md). No publication or Lean formalization change accompanies this revision.
