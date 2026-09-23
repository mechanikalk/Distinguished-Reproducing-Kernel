# No Free Parameters: The Fixed Point Law

The current working manuscript is the **35-page two-section response extension**, dated September 12, 2026. It calculates both carried sections' response and derives a contact foliation and geometric return from the same candidate.

| Version | Reading copy | Editable source |
| --- | --- | --- |
| Current: full pair response, contact fibers and geometric return | [PDF](pdf/no-free-parameters-hybrid.pdf) | [Main TeX](tex/no-free-parameters-hybrid.tex) and seven included files in `tex/` |
| Preserved: 30-page section-state extension | [PDF](archive/section-state-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/section-state-2026-09-12/README.md) |
| Preserved: 25-page operator extension | [PDF](archive/operator-extension-2026-09-11/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/operator-extension-2026-09-11/README.md) |
| Preserved: 14-page geometry and kernel version | [PDF](pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](archive/geometry-kernel-2026-09-11/README.md) |
| Previous repository version | [Archived PDF](archive/pre-manuscript-sync-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Archived TeX](archive/pre-manuscript-sync-2026-09-12/tex/no-free-parameters-hybrid.tex) |

Section 14 calculates the complete coherent-pair response with both endpoints and both actual section phases varying. The map retaining the anchor section and complex overlap has rank seven and three-dimensional contact fibers. Each fiber carries a geometric phase and a cyclic complex horizontal line, with an explicit periodic generator. The full section lift has multiple homogeneous weights, and the full pair response retains the transverse directions. Identifying the admitted state domain and complete response channel remains a joint construction question. No universal anchor or contrast is imposed. See [revision notes](REVISION_NOTES.md) and [verification](VERIFICATION.md).

From this folder, run `make pdf`. From the repository root, `make pdf` builds the same current manuscript. Build intermediates go in `.build/` by default; the reading copy goes in `pdf/`. Exact checks and saved results are in `verification/`.

The preserved 14-, 25- and 30-page snapshots have independent build recipes. Snapshot documentation retains its historical context; use the table above for current locations. Their hash manifests protect the preserved files.

[All integrated manuscript versions](../../docs/updated-manuscripts-2026-09-12.md). No publication or Lean formalization change accompanies this revision.
