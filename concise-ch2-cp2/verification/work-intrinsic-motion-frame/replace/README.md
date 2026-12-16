# Replacement proofs for historical statements

This supplement checks 35 new proofs of the exact earlier statements, together with 35 helper theorems. It uses the old compiled library for elaboration and keeps the original sources unchanged. The [index](replace-index.md) lists the substitutions, axiom sets of the former proofs and library counts per result.

| Source | Original names recovered | Other theorems |
|---|---:|---:|
| [Cubic certificate and translation](Cubic.lean) | 18 | 2 |
| [Native equation and Boolean semantics](Native.lean) | 5 | 4 |
| [Scope, substitution and proof search](Scope.lean) | 12 | 29 |

The displaced proofs used `propext` alone in 22 cases, `Quot.sound` and `propext` in 12 cases, and all three standard axioms for `Concise.CubicCertificate.certified_coefficients`. All 70 new theorem terms have empty axiom lists. The [statement comparison](replace-history.json) reproduces the original printed signatures from the pinned archive. Lean also checked the old and new type expressions and their universe parameters for equality. In a separate branch of the replayed kernel, Lean accepted the replacement constants as proofs of the corresponding statements under all 35 original names.

## Scope

The [replay report](replace-audit.json) contains all submitted types in `types`, module and kind in `entries`, a dependency set for each of the 70 theorems in `paths` and their union in `legacy`. This union contains 1,185 declarations including 456 proofs. Of the 35 replacements, 28 have no Mathlib terms in their individual dependency sets and 10 have no Mathlib, Batteries or Drk terms. The full union includes 5 Mathlib, 4 Batteries and 203 Drk declarations. The [external inventory](replace-external.md) identifies them all. Importing the old library for this separate audit brings these libraries into the elaborator.

The two remaining statements on the earlier shortlist are `ConstructiveScope.derivation` and `ConstructiveScope.complete`. [The scope proofs](Scope.lean#L619) derive double negation of proof existence and characterize the exact stronger statement by stability of the relevant closed supported truths. [The search formulation](Scope.lean#L685) expresses this as double-negation elimination for success of the encoded proof search on these inputs. Neither equivalence gives an unconditional extraction of the proof witness.

## Kernel and membership checks

The [kernel log](replace-replay.log) covers 5,875 submitted declarations, with the additional recording machinery included. The kernel started empty at trust level zero, regenerated 112 additional recursors, and rejected a corrupted control proof. The dependency inventory excludes all 2,718 axiom-dependent old proofs, including the 35 displaced names. The separate restoration check took place after checking the closure.

For every one of the 3,955 submitted theorem terms the checker constructed verified-bit, first-step and radial-state recordings, as well as universal finite-depth recordings under `WholeComparison`. The 35 replacements enter the recording checks under their new names and their original types. These checks use each theorem’s proof and retain its hypotheses. They do not eliminate a premise by recording it. Counts overlap the other replays.

## Rechecking

From the parent directory use `python3 -B replace/check_replace.py` for the offline evidence check. It reconstructs [the exact Lean input](replace-input.txt) from the three sources and the pinned `PairedRecovery.zip`, verifies the saved hashes and inventories, and requires no upstream installation.

A fresh kernel check uses the original compiled libraries and pinned Lean 4.29.1 installation in the verification workspace. From the same parent directory run

```sh
ulimit -s 65520
python3 -B replace/replay_replace.py
```

The replay reads the existing modules and checks the sources through standard input. It does not invoke a build in the old project.

