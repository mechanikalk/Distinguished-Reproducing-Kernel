# Distinguished Reproducing Kernel

For the compact-dual Lean proofs, start with [the datum and six proof packages](concise-ch2-cp2-rh/README.md). [Arrow of time](concise-ch2-cp2-rh/arrow-of-time/README.md) covers stage order and kernel reconstruction.

Current manuscript copies were integrated on September 12, 2026. See the
[updated manuscript index](docs/updated-manuscripts-2026-09-12.md) for the DRK
foundation, extended FPL, preserved 14-page FPL and standalone Casimir paper.
The overview below documents the earlier formalization program; current
manuscript claims and scope are recorded in the linked revisions.

Karl J. Kreder III, "No Free Parameters -- The Fixed Point Law: The
Distinguished Reproducing Kernel and the Unique Selection of CH^2",
May 2026.

## Overview

A reproducing kernel usually starts as structure on a Hilbert space of
functions.  The Distinguished Reproducing Kernel reverses that order.  It asks
for a kernel \(K\) whose diagonal generates a geometry, whose geometry defines
the natural function space, and whose induced function space has \(K\) as its
own reproducing kernel.

In other words, the kernel is not placed on a previously chosen geometry.  The
kernel must reproduce itself under the geometry it generates:

```text
kernel K -> induced geometry g_K -> induced function space H_K(Sigma)
         -> reproducing kernel of H_K(Sigma) is K again
```

The central thesis is uniqueness.  Among the kernels that survive the analytic
and geometric consistency tests, exactly one kernel can reproduce itself in
this way.  That kernel is the Distinguished Reproducing Kernel (DRK).

## From DRK to the Fixed Point Law

The Fixed Point Law is the selection principle produced by the DRK condition.
It says that self-reproduction leaves no independent continuous normalization
freedom.  If a scalar, radial, boundary-contact, kernel-scale, or curvature
normalization could be chosen independently, then the kernel would not close
back onto itself as the reproducing kernel of its own induced geometry.

The FPL manuscript tracks this collapse through four layers:

1. Scalar obstruction: an uncancelled scalar residue is detected as a failed
   projective branch.
2. Boundary contact rigidity: the boundary/contact residue must be standard
   and cannot carry non-radial angular deformation data.
3. Global Bergman rigidity: the surviving invariant kernel is forced into the
   Bergman power-law class.
4. Exterior absorption: the remaining contact degree is absorbed through a
   single selected reproduction channel, forcing complex dimension \(2\).

The resulting branch is the canonically normalized complex hyperbolic plane
\(\mathbf{CH}^2\), hence real dimension four.

## Exact Closure

The formal closure datum used in the FPL proof keeps two pieces visible:

```text
T_K(Sigma) = (K, Sigma'), with K strictly contained in Sigma'
```

The maintained kernel \(K\) is preserved inside the closed state
\(\Sigma'\), but it does not exhaust that state.  This distinction prevents
the proof from collapsing the whole closed state into the kernel while still
recording the kernel-level fixed point selected by the DRK condition.

In Lean, this state-level primitive is represented by `ExactClosedState` in
`Drk/Papers/Common/Reproduction.lean`.

## Repository Layout

This repository is the active DRK/FPL formalization workspace.  It collects the
paper sources, generated PDFs, claim tables, Lean maps, upstream-candidate
geometry primitives, and Lean files for the proof ladder.

- `papers/no-free-parameters/tex/no-free-parameters-hybrid.tex` - source for the
  standalone FPL manuscript.
- `papers/no-free-parameters/pdf/no-free-parameters-hybrid.pdf` - generated
  manuscript PDF.
- `papers/` - paper-first workspaces.  Each active paper has `pdf/`, `tex/`,
  `claims.md`, and `lean.md` where applicable.
- `Drk/` and `Drk.lean` - Lean source files.
- `Drk/Upstream/` - reusable primitives for Hermitian kernels, Bergman
  kernels, Kahler potentials, the complex ball, and related infrastructure.
- `docs/companion-papers.md` - index of FPL companion and downstream sources.
- `docs/reference-set.md` - local paper reference manifest for the broader
  `~/projects/physics` corpus.
- `docs/roadmap.md` - formalization roadmap.
- `lakefile.lean` and `lean-toolchain` - Lean package configuration.

## Active Paper Tracks

- `papers/no-free-parameters/` - the main FPL/DRK selection manuscript.
- `papers/u2-stabilizer-selection/` - compact local stabilizer consequence of
  the selected `CH^2` branch.
- `papers/finite-closure-symmetry-ch2/` - intrinsic finite closure symmetry of
  the selected `CH^2` branch, organized by its rank-three carrier and rank-two
  local frame.
- `papers/yang-mills-mass-gap/` - compact dual color-sector mass gap from the
  fixed-locus stiffness and rank-three carrier Casimir of the compact dual
  object.
- `papers/finite-boundary-load-cosmological-rebranching/` - finite `S^3`
  boundary/contact load and metric-branch release.
- `papers/manyverse-reorigin-covering/` - persistent reorigin nodes and
  radiation/contact covering.
- `papers/inflation-s3-gate/` - the pre-radiative `S^3` gate and
  radiation-exclusion mechanism.
- `papers/origin-energy-time-momentum-mass/` - classical energy, time,
  momentum, and mass as representatives of closure contrast, progression, and
  sectoral response.
- `papers/dark-closure-load-second-order-theta-response/` - galaxy-scale
  dark-matter phenomenology as the metric projection of the second radial
  closure response.
- `papers/thermodynamic-closure-pressure-dark-energy/` - dark energy as
  thermodynamic closure pressure, deriving the cosmological-constant
  representative from exact closure.
- `papers/extended-general-relativity/` - source-side extension of the
  Einstein metric representative by retaining radial closure response and mixed
  sectoral cross terms.
- `papers/thermodynamics/` and `papers/thermodynamics-across-scales/` -
  thermodynamic identities and scale-transfer targets.

## Lean Namespace

```lean
Drk.NoFreeParameters
```

The current FPL revision and verification notes are tracked in
`papers/no-free-parameters/REVISION_NOTES.md` and `VERIFICATION.md`.
Thermodynamic downstream primitives are currently exposed through
`Drk.Papers.Thermodynamics`.

## Build

This package uses Lean `v4.29.1` and Lake-managed mathlib.

```sh
cd /Users/socrates/projects/physics/fpl
lake update
lake exe cache get
lake build
```
