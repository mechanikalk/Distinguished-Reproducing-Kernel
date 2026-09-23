# No Free Parameters: The Fixed Point Law

The current working manuscript is the **30-page section-state extension**, dated September 12, 2026. It develops an explicit pair-valued candidate and tests its response within the same paper workspace.

| Version | Reading copy | Editable source |
| --- | --- | --- |
| Current: explicit section-state candidate and geometric response | [PDF](pdf/no-free-parameters-hybrid.pdf) | [Main TeX](tex/no-free-parameters-hybrid.tex) and the six included files in `tex/` |
| Preserved: 25-page operator extension | [PDF](archive/operator-extension-2026-09-11/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/operator-extension-2026-09-11/README.md) |
| Preserved: 14-page geometry and kernel version | [PDF](pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](archive/geometry-kernel-2026-09-11/README.md) |
| Previous repository version | [Archived PDF](archive/pre-manuscript-sync-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Archived TeX](archive/pre-manuscript-sync-2026-09-12/tex/no-free-parameters-hybrid.tex) |

The extension treats the restrictions jointly and now calculates `T_K^sec`, its predecessor domains, its coherent-state metric and response jets, and the geometric phase and complex horizontal line on a regular pointed-contrast level. The carried-anchor variant reproduces both section components with the same action. Full whole-state realization and the stated identification questions remain open. See [revision notes](REVISION_NOTES.md) and [verification](VERIFICATION.md).

From this folder, run `make pdf`. From the repository root, `make pdf` builds the same current manuscript. Build intermediates go in `.build/` by default; the reading copy goes in `pdf/`. Exact checks and saved results are in `verification/`.

The earlier 14-page and 25-page snapshots remain independently buildable with their own Makefiles. Imported snapshot notes retain their original workspace context; use the table above for the repository locations.

[All integrated manuscript versions](../../docs/updated-manuscripts-2026-09-12.md). No publication or Lean formalization change was made by this integration.
