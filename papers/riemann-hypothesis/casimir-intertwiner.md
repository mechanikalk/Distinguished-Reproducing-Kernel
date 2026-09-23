# A Kernel-Derived Casimir Intertwiner

The current standalone revision is dated September 11, 2026 and has **11 pages**. It begins with the signed kernel of the compact-dual pair, with the negative branch on CH2, and develops boundary transport, operator domains and conditional arithmetic Gram obstructions.

- [Current PDF](pdf/Kernel_Derived_Casimir_Intertwiner.pdf)
- [Current TeX](tex/main-casimir-boundary-intertwiner.tex)
- [Revision notes](casimir-intertwiner-revision-notes.md)
- [Numerical companion](scripts/casimir_boundary_transport.py)
- [Regression checks](scripts/test_casimir_boundary_transport.py)
- [Pinned dependency](scripts/casimir-intertwiner-requirements.txt)
- [Original release manifest](casimir-intertwiner-original-release-manifest.json)
- [Previous PDF](archive/pre-manuscript-sync-2026-09-12/pdf/Kernel_Derived_Casimir_Intertwiner.pdf)
- [Previous source](archive/pre-manuscript-sync-2026-09-12/tex/main-casimir-boundary-intertwiner.tex)

Run `make casimir` here, or `make -C papers/riemann-hypothesis casimir` from the repository root. The output is the reading copy above. To repeat the recorded 16 numerical checks, use Python 3.12 or later with the pinned NumPy dependency, then run `make check-casimir PYTHON=/absolute/path/to/python`. The checks run from `scripts/`.

The arithmetic realization remains conditional; this paper does not claim a proof of the Riemann hypothesis. The original release manifest records filenames before their relocation into `tex/`, `pdf/` and `scripts/`; the original README and Makefile remain in the source workspace.

Integrated September 12, 2026. The other RH manuscripts and existing claim/Lean maps were not changed. [Manuscript integration index](../../docs/updated-manuscripts-2026-09-12.md).
