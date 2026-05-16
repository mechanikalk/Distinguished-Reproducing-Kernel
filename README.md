# No Free Parameters

Karl J. Kreder III, "No Free Parameters -- The Fixed Point Law: The
Distinguished Reproducing Kernel and the Unique Selection of CH^2",
April 26, 2026.

## Contents

- `source/No_Free_Parameters-19.pdf` - local copy of the source PDF.
- `source/companions/` - companion PDFs for scalar obstruction and Bergman
  rigidity.
- `source/no-free-parameters.tex` - working TeX transcription scaffold.
- `docs/companion-papers.md` - index of companion sources and likely
  formalization targets.
- `docs/claims.md` - proposed theorem and dependency table.
- `docs/roadmap.md` - formalization roadmap.
- `Drk/` and `Drk.lean` - Lean source files.
- `lakefile.lean` and `lean-toolchain` - Lean package configuration.

## Lean Namespace

```lean
Drk.NoFreeParameters
```

## Build

This paper package uses Lean `v4.29.1` and Lake-managed mathlib.

```sh
cd /Users/socrates/projects/drk/NoFreeParameters
lake update
lake exe cache get
lake build
```
