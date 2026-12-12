# Frozen starting set

Imported September 18, 2026. This folder is part of the existing fpl Git
repository but has its own Lake package. The original workspace was not edited.

| ID | Authoritative reading copy | Source status |
| --- | --- | --- |
| DRK-2026-09-11 | [9-page PDF](../papers/distinguished-reproducing-kernel/pdf/distinguished_reproducing_kernel.pdf) | Latest integrated local foundation draft; explicitly unpublished. Matching `tex/main.tex` copied from fpl. |
| LOGICALITY-2026-06-15 | [12-page PDF](../papers/logicality/pdf/logicality.pdf) | [Zenodo 20703221](https://zenodo.org/records/20703221), June 15, 2026, latest published deposit. MD5 `cc2ab593e7b1ca5f873442e627119238`. Local `tex/main.tex` is a companion, not a deposited source. |
| FPL-v6 | [12-page PDF](../papers/no-free-parameters/pdf/no-free-parameters-hybrid.pdf) | [Zenodo 20596855](https://zenodo.org/records/20596855), June 8, 2026, latest published deposit. MD5 `66c752a0abb85fa0efe8ba795a4aae47`. |
| ALG-2026-09-18 | [Algebraic intake](../algebraic/IMPORT.md) | Local folder snapshot, preserving CH², CP², compact-dual invariants, notes, and historical formalization. |
| THERMO-v2 | [17-page PDF](../papers/thermodynamics/pdf/thermodynamics.pdf) | [Zenodo 19645642](https://zenodo.org/records/19645642), April 18, 2026, latest published deposit. MD5 `89fbfa616343981cabebabab328033cb`. |

The three `*-zenodo-latest.json` files in [provenance/](provenance/) were retrieved
from `/api/records/<id>/versions/latest`; each resolved to the record listed
above. Separate record responses for FPL and thermodynamics are also preserved. Publication
here means a public Zenodo preprint deposit, not a claim of peer review.

The published FPL PDF is the archived June 8 selection-state version, not the
September 45-page working extension or the September 14-page proposed revision.
Its local TeX companion comes from the same archived selection-state snapshot;
it was not deposited on Zenodo. Treat the published PDF as authoritative if
source/rendering differences appear. Thermodynamics TeX was explicitly
reconstructed in fpl; it is not asserted to be the original publishing source.

[source-manifest.json](source-manifest.json) records every copied file's exact
original path, role, size, SHA-256, and MD5. Generated caches, TeX intermediates,
and `.DS_Store` files were excluded from algebraic; the omissions are listed.
No inherited claims.md/lean.md files were adopted for the four paper tracks.
Algebraic's historical documentation is preserved as reference, not recertified.
