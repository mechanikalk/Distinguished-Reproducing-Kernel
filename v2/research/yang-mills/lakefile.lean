import Lake
open Lake DSL

package «yang_mills» where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

-- Reviewed v2 sources, frozen from ../hilbert-polya. Builds remain local here.
lean_lib Drk where
  srcDir := "upstream/drk-hilbert-polya"

lean_lib HilbertPolya where
  srcDir := "upstream/drk-hilbert-polya"

@[default_target]
lean_lib YangMills where

lean_lib YangMillsChecks where
  roots := #[`checks]
  globs := #[.submodules `checks]

