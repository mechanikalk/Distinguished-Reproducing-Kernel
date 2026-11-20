import Lake
open Lake DSL

package particles where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

lean_lib Drk where
  globs := #[.submodules `Drk]
lean_lib HilbertPolya where
  globs := #[.submodules `HilbertPolya]
@[default_target]
lean_lib Particles where
lean_lib ParticleChecks where
  roots := #[`checks.ParticleChecks]
