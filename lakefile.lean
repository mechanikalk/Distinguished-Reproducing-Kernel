import Lake
open Lake DSL

package «drk_v2» where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

@[default_target]
lean_lib Drk where

-- Built explicitly by scripts/check_paper.py, not by the default target.
-- Lake tracks each check's complete import graph and replays its axiom reports.
lean_lib CheckSuite where
  roots := #[`checks]
  globs := #[.submodules `checks]
  moreLeanArgs := #["-j1"]

-- Research additions are separate from the immutable paper namespace.
lean_lib HilbertPolya where

lean_lib HilbertPolyaChecks where
  roots := #[`hp_checks]
  globs := #[.submodules `hp_checks]
  moreLeanArgs := #["-j1"]
