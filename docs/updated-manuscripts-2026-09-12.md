# Updated manuscripts — September 12, 2026

The manuscripts developed in `/Users/socrates/Documents/New project 3` are now integrated into the existing paper folders. The current working versions and the preserved FPL version are listed separately below.

| Manuscript | Reading copy | Editable source | Status |
| --- | --- | --- | --- |
| The Distinguished Reproducing Kernel | [PDF](../papers/distinguished-reproducing-kernel/pdf/distinguished_reproducing_kernel.pdf) | [main.tex](../papers/distinguished-reproducing-kernel/tex/main.tex) | Current 9-page foundation revision |
| No Free Parameters: The Fixed Point Law | [Extended PDF](../papers/no-free-parameters/pdf/no-free-parameters-hybrid.pdf) | [Main source](../papers/no-free-parameters/tex/no-free-parameters-hybrid.tex) | Current 45-page dual-composite and restricted-transport extension, with nine included TeX files |
| No Free Parameters: The Fixed Point Law | [Earlier anchor-response PDF](../papers/no-free-parameters/archive/anchor-response-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](../papers/no-free-parameters/archive/anchor-response-2026-09-12/) | Preserved 40-page anchor-response extension |
| No Free Parameters: The Fixed Point Law | [Earlier paired-response PDF](../papers/no-free-parameters/archive/paired-response-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](../papers/no-free-parameters/archive/paired-response-2026-09-12/) | Preserved 35-page paired-response extension |
| No Free Parameters: The Fixed Point Law | [Earlier section-state PDF](../papers/no-free-parameters/archive/section-state-2026-09-12/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](../papers/no-free-parameters/archive/section-state-2026-09-12/) | Preserved 30-page section-state extension |
| No Free Parameters: The Fixed Point Law | [Earlier operator PDF](../papers/no-free-parameters/archive/operator-extension-2026-09-11/pdf/no-free-parameters-hybrid.pdf) | [Source snapshot](../papers/no-free-parameters/archive/operator-extension-2026-09-11/) | Preserved 25-page operator extension |
| No Free Parameters: The Fixed Point Law | [Preserved PDF](../papers/no-free-parameters/pdf/No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf) | [Self-contained source snapshot](../papers/no-free-parameters/archive/geometry-kernel-2026-09-11/) | Preserved 14-page geometry-and-kernel version |
| A Kernel-Derived Casimir Intertwiner | [PDF](../papers/riemann-hypothesis/pdf/Kernel_Derived_Casimir_Intertwiner.pdf) | [Main source](../papers/riemann-hypothesis/tex/main-casimir-boundary-intertwiner.tex) | Current 11-page standalone revision |

The FPL extension retains the geometric and compact-dual kernel results and adds local response, generated operators, thermodynamic measure transport, predecessor-history restrictions, and an explicit section-state candidate with coherent and pointed geometric response. The complete pair response gives canonical anchor transport, return compatibility, and a curvature restriction on domains admitting that transport. Section 16 now develops both proposed alternatives: an exact dual-product kernel with an equal-contrast relative Hom return, and restricted response leaves retaining the signed bulk geometry. The relative operator has period `6 pi`; this is distinguished from return of the complete composite state. It does not claim construction of a full admissible whole-state closure operator. All five preserved FPL extensions remain independently buildable from their source snapshots.

## Builds and supporting files

Run from the repository root:

```sh
make pdf
make -C papers/distinguished-reproducing-kernel pdf
make -C papers/no-free-parameters pdf
make -C papers/riemann-hypothesis casimir
```

The root `make pdf` builds the current extended FPL. Revision and verification notes accompany the manuscripts at their paper roots. The FPL checks are in [verification/](../papers/no-free-parameters/verification/). The Casimir numerical companion and tests are in [scripts/](../papers/riemann-hypothesis/scripts/), with dependencies recorded in [casimir-intertwiner-requirements.txt](../papers/riemann-hypothesis/scripts/casimir-intertwiner-requirements.txt).

## Preservation and scope

Files replaced during integration were first snapshotted with their relative paths intact under each affected paper's `archive/pre-manuscript-sync-2026-09-12/`:

- [DRK prior files](../papers/distinguished-reproducing-kernel/archive/pre-manuscript-sync-2026-09-12/)
- [FPL prior files](../papers/no-free-parameters/archive/pre-manuscript-sync-2026-09-12/)
- [Casimir prior files](../papers/riemann-hypothesis/archive/pre-manuscript-sync-2026-09-12/)

The response calculus and thermodynamics papers were reviewed; their manuscripts were not changed by this integration. The updated manuscripts remain local working versions and have not been published through this synchronization. Existing `claims.md` and `lean.md` files are legacy maps and do not establish Lean verification of these revisions.
