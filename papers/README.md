# Paper Workspaces

Each paper folder is the human-facing workspace for that paper:

- `tex/` contains editable TeX sources or a note when the standalone TeX source
  has not been reconstructed yet.
- `pdf/` contains source PDFs and generated PDFs.
- `claims.md` tracks the paper-local theorem and dependency table.
- `lean.md` maps the paper to canonical Lean modules under `Drk/Papers/...`.

Canonical Lean source remains under `Drk/Papers/...` to keep Lake imports
stable.  Shared and upstream-candidate primitives remain under `Drk/Papers/Common`
and `Drk/Upstream`.

The full local PDF reference set is tracked in
[../docs/reference-set.md](../docs/reference-set.md).  Add a paper-local
workspace here when a reference moves from indexed source to active
formalization target.

## Active Downstream Cosmology Papers

- `finite-boundary-load-cosmological-rebranching/`
  - Big-Bang/rebranching as metric-branch release from saturated `S^3`
    boundary/contact load.
  - First Lean target: boundary-load algebra and radius selection.
- `manyverse-reorigin-covering/`
  - Persistent reorigin nodes, finite-multiplicity radiation/contact cover,
    and covering-rather-than-packing geometry.
  - First Lean target: finite cover lemma.
- `inflation-s3-gate/`
  - Inflation as the pre-radiative `S^3`-only gate separating external
    support from internal photon inheritance.
  - First Lean target: gate-sector interfaces and radiation-exclusion
    factorization.

## Active Downstream Working Papers

- `u2-stabilizer-selection/` contains the editable TeX, generated PDF,
  claim table, and Lean map for the local compact-stabilizer consequence
  of the FPL-selected `CH^2` branch.
- `local-global-geometry/` contains an upstream theorem-spine manuscript,
  claim table, and Lean map for the descent theorem behind local evolution and
  global consistency, with physical frameworks only as final specializations.
