# No Free Parameters: The Fixed Point Law

The current working manuscript is the **25-page operator extension**, dated September 11, 2026. It was integrated into this paper workspace on September 12.

| Version | Reading copy | Editable source |
| --- | --- | --- |
| Current: geometry, compact-dual kernels and generated operators | [PDF](pdf/no-free-parameters-hybrid.pdf) | [Main TeX](tex/no-free-parameters-hybrid.tex) and the five included files in `tex/` |
| Preserved: 14-page geometry and kernel version | [PDF](pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](archive/geometry-kernel-2026-09-11/README.md) |
| Previous repository version | [Archived PDF](archive/pre-manuscript-sync-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Archived TeX](archive/pre-manuscript-sync-2026-09-12/tex/no-free-parameters-hybrid.tex) |

The extension treats the restrictions jointly and derives operator components, local response, measure transport and predecessor-history restrictions. Full whole-state realization and the stated identification questions remain open. See [revision notes](REVISION_NOTES.md) and [verification](VERIFICATION.md).

From this folder, run `make pdf`. From the repository root, `make pdf` builds the same current manuscript. Build intermediates go in `.build/` by default; the reading copy goes in `pdf/`. Exact checks and saved results are in `verification/`.

The earlier 14-page snapshot remains independently buildable with its own Makefile. Imported snapshot notes retain their original workspace context; use the table above for the repository locations.

[All integrated manuscript versions](../../docs/updated-manuscripts-2026-09-12.md). No publication or Lean formalization change was made by this integration.
