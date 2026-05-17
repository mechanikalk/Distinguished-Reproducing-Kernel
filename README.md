# No Free Parameters

Karl J. Kreder III, "No Free Parameters -- The Fixed Point Law: The
Distinguished Reproducing Kernel and the Unique Selection of CH^2",
April 26, 2026.

## Repository

This is the active FPL formalization workspace at
`/Users/socrates/projects/physics/fpl`.  It collects the paper source,
companion-paper claim tables, upstream-candidate primitives, and Lean files
for the proof ladder toward the fixed point law.

## Contents

- `papers/` - paper-first workspaces.  Each paper has `pdf/`, `tex/`,
  `claims.md`, and `lean.md` where applicable.
- `papers/no-free-parameters/tex/no-free-parameters.tex` - unified manuscript
  source.
- `papers/no-free-parameters/pdf/no-free-parameters-unified.pdf` - generated
  unified manuscript PDF.
- `docs/companion-papers.md` - index of companion sources and likely
  formalization targets.
- `docs/roadmap.md` - formalization roadmap.
- `Drk/` and `Drk.lean` - Lean source files.
- `lakefile.lean` and `lean-toolchain` - Lean package configuration.

## Lean Namespace

```lean
Drk.NoFreeParameters
```

## Current Primitive

The FPL exact-closure primitive is formalized as a state-level transform

```text
T_K(Sigma) = (K, Sigma'), with K strictly contained in Sigma'
```

rather than as an identification of the maintained kernel with the whole
closed state.  The Lean carrier is `ExactClosedState` in
`Drk/Papers/Common/Reproduction.lean`, and the FPL claim table tracks the
threaded exports in `papers/no-free-parameters/claims.md`.

## Build

This paper package uses Lean `v4.29.1` and Lake-managed mathlib.

```sh
cd /Users/socrates/projects/physics/fpl
lake update
lake exe cache get
lake build
```
