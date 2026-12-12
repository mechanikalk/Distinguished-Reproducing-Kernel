import Lake
open Lake DSL

-- Keep the snapshot's package identity so unchanged proof artifacts can be
-- validated and reused. Sources and caches remain in this independent copy.
package «drk_v2» where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

lean_lib Drk where

@[default_target]
lean_lib Concise where

-- Built explicitly by scripts/check_lean_axioms.py, not by the default target.
-- Lake tracks each check's complete import graph and replays its axiom reports.
lean_lib CheckSuite where
  roots := #[`checks]
  globs := #[.submodules `checks]
  moreLeanArgs := #["-j1"]
