# No Free Parameters: The Fixed Point Law

The current working manuscript is the **45-page dual-composite and restricted-transport extension**, dated September 12, 2026. It develops both an explicit compact-dual composite and response domains that preserve geometry with less anchor transport.

| Version | Reading copy | Editable source |
| --- | --- | --- |
| Current: dual composition and geometry with restricted transport | [PDF](pdf/no-free-parameters-hybrid.pdf) | [Main TeX](tex/no-free-parameters-hybrid.tex) and nine included files in `tex/` |
| Preserved: 40-page anchor-response extension | [PDF](archive/anchor-response-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/anchor-response-2026-09-12/README.md) |
| Preserved: 35-page paired-response extension | [PDF](archive/paired-response-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/paired-response-2026-09-12/README.md) |
| Preserved: 30-page section-state extension | [PDF](archive/section-state-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/section-state-2026-09-12/README.md) |
| Preserved: 25-page operator extension | [PDF](archive/operator-extension-2026-09-11/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](archive/operator-extension-2026-09-11/README.md) |
| Preserved: 14-page geometry and kernel version | [PDF](pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](archive/geometry-kernel-2026-09-11/README.md) |
| Previous repository version | [Archived PDF](archive/pre-manuscript-sync-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Archived TeX](archive/pre-manuscript-sync-2026-09-12/tex/no-free-parameters-hybrid.tex) |

Section 15 reconstructs the complete pair response and derives an eight-dimensional bound for domains admitting all canonical anchor transport. Section 16 identifies that fixed-overlap level as the complex-frame bundle: four anchor directions plus four frame directions. It constructs the kernel on the dual product and an equal-contrast relative Hom response with generator `J/3` and period `6 pi`. That relative period is distinguished from return of the complete composite state.

The alternative construction has four-dimensional leaves retaining the signed bulk metric, radial response, and contact return. A carried curve permits some nonzero anchor motion. Direction-dependent transport rules are tested by their brackets; several apparently smaller rules restore the eight-dimensional bound. Both proposals remain candidates for the same joint operator, state, and response identification. See [revision notes](REVISION_NOTES.md) and [verification](VERIFICATION.md).

From this folder, run `make pdf`. From the repository root, `make pdf` builds the same current manuscript. Build intermediates go in `.build/` by default; the reading copy goes in `pdf/`. Exact checks and saved results are in `verification/`.

The preserved 14-, 25-, 30-, 35- and 40-page snapshots have independent build recipes. Snapshot documentation retains its historical context; use the table above for current locations. The 25-, 30-, 35- and 40-page archives include hash manifests.

[All integrated manuscript versions](../../docs/updated-manuscripts-2026-09-12.md). No publication or Lean formalization change accompanies this revision.
