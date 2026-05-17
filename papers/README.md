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

