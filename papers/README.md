# Paper Workspaces

[September 2026 updated manuscripts and preserved versions](../docs/updated-manuscripts-2026-09-12.md)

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

- `symmetries-explanatory-note/` contains the prose-led explanatory note
  *Symmetry from Geometry: The CH2/CP2 Compact Dual*, with prior work,
  Killing vectors, holomorphic data, induced transport, and the carrier/frame
  determinant construction, representation table, spinor and Lorentzian
  examples, source notes, and an [reading draft](symmetries-explanatory-note/pdf/symmetries-explanatory-note.pdf).
- `distinguished-reproducing-kernel/` contains the standalone DRK
  exact-closure manuscript, generated PDF, claim table, and Lean map for the
  primitive pair-valued closure datum and kernel-generated geometry.
- `first-arithmetic-shadow-exact-closure/` contains the standalone
  interpretive note reading the FPL dimension-forcing chain as the first
  arithmetic shadow \(1+1=2\), with generated PDF, claim table, and Lean map.
- `ch2-admissibility-mathematics/` contains the standalone CH2-admissibility
  of mathematics manuscript, generated PDF, claim table, and Lean map for
  reality-value and paradox dissolution.
- `ch2-sectoral-entropic-complexity/` contains the standalone sectoral
  complexity manuscript, generated PDF, claim table, and Lean map for
  CH2-admissible mathematical complexity as entropy-weighted geodesic cost.
- `simulation-logicality-paradox-test/` contains the standalone simulation
  logicality manuscript, generated PDF, claim table, and Lean map for the
  paradox test and no-free-simulation theorem.
- `logicality-incompleteness-godel/` contains the standalone logicality incompleteness and Godel/DRK admissibility manuscript, generated PDF, claim table, and Lean map for the domain-relative logicality bridge.
- `u2-stabilizer-selection/` contains the editable TeX, generated PDF,
  claim table, and Lean map for the local compact-stabilizer consequence
  of the FPL-selected `CH^2` branch.
- `finite-closure-symmetry-ch2/` contains the new intrinsic finite closure
  symmetry manuscript, claim table, and Lean map for the rank-three carrier
  and rank-two local-frame structure on the FPL-selected `CH^2` branch.
- `yang-mills-mass-gap/` contains the compact dual mass-gap replacement paper,
  generated PDF, and claim table for the theorem `H_CC^cd=(3/4)C_2` internal
  to the compact dual object, closing the former carrier-stiffness gap target
  without using the response jet.
- `baryon-asymmetry-energy-loaded-residue/` contains the math-first working
  paper, claim table, and Lean map for baryon asymmetry as the odd projection
  of an energy-loaded residue line under the finite `CH^2` symmetry package.
- `local-global-geometry/` contains an upstream theorem-spine manuscript,
  claim table, and Lean map for the descent theorem behind local evolution and
  global consistency, with physical frameworks only as final specializations.
- `generalized-forces/` contains the revised response-calculus manuscript,
  generated PDF, claim table, and Lean map introducing `G_K` and `bar G_K` for
  radial metric projection.
- `unified-closure-response-equation/` contains the unified projection
  manuscript, claim table, and Lean map for deriving sector assignments to
  traditional phenomenology and auditing which characteristics survive the
  `CH^2` to `R^3` projection.
- `origin-energy-time-momentum-mass/` contains the representative-projection
  manuscript, generated PDF, claim table, and Lean map for energy, time,
  momentum, and mass as classical readings of exact closure objects.
- `dark-closure-load-second-order-theta-response/` contains the galaxy-scale
  dark-closure manuscript, generated PDF, claim table, and Lean map treating
  dark-matter phenomenology as the metric projection of `H_ThetaTheta`.
- `thermodynamic-closure-pressure-dark-energy/` contains the dark-energy
  closure-pressure manuscript, generated PDF, claim table, and Lean map deriving
  the cosmological-constant representative from exact closure.
- `gravitational-structure/` contains the revised gravity manuscript, generated
  PDF, claim table, and Lean map for gravity as the canonical Hamilton-Jacobi
  completion of the radial-metric projection sector with `bar G_K` imported as
  branch-background metric coupling.
- `einstein-spacetime/` contains the revised spacetime-reconstruction
  manuscript, generated PDF, claim table, and Lean map importing the completed
  radial-metric canonical sector and `bar G_K`.
- `extended-general-relativity/` contains the source-side metric-projection
  manuscript, generated PDF, claim table, review note, and Lean map for
  retaining radial self-response and mixed sectoral cross terms in the
  covariant metric representative.
- `navier-stokes-dominant-balance/` contains the working manuscript, Clay gap
  checklist, review note, claim table, and Lean map for Navier-Stokes as the
  first stable local dominant-balance law in a DRK fluid-sector representation.
