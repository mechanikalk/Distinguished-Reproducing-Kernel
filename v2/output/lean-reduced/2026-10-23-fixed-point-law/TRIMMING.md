# Paper-copy reduction log

All edits apply to the separate `source/` copy. The original working tree and
manuscript are unchanged. `original-lean-source.tar.gz` preserves the 797
captured files, including working-tree changes. The first reduced package and
its verification records are preserved separately in `pass-1/`. The second
reduced package is preserved in `pass-2/`; the third in `pass-3/`.

## First pass

The manuscript-to-declaration map selected 38 roots from 20 modules, including
all 13 declarations in the manuscript's formalization table. Six initial
source trims removed alternative candidate/exclusion, phase, and boundary
response branches. Their import closure contained 141 project modules.
The original 391 check files were replaced by one focused check module.

## Second pass

The second pass recursively inspected constants referenced by the compiled
types and proof terms of those same 38 roots. The required project constants
come from 54 modules. Each retained module contributes to that graph; no
unreachable or import-only compatibility module remains.

Unused declarations inside those modules were then removed. This eliminates
87 additional modules and reduces project source from 28,711 to 5,343 lines.
That pass left 437 explicit declarations:

- 431 occur in the compiled dependency closure.
- Six reflexive/simplification helpers are referenced by retained tactic
  scripts even though elaboration removes their names from proof terms:
  `pairBlock_outer`, `jetMap_apply`, and four private quaternionic probe lemmas.

There are no unclassified declarations or unused convenience wrappers.
Structures remain whole, including every original field. Every retained
statement and proof body matches the original after ignoring comments and
whitespace. No theorem was replaced with an assumption or given new premises.
This is a dependency slice of the existing proofs, not a claim that no
shorter equivalent proof could be written.

## Third pass

An independent review confirmed that all 38 roots support current manuscript
claims. Four aggregate imports cover their complete 54-module dependency
closure, replacing the 20 direct imports in `Drk.lean`.

The five broad `Mathlib.Tactic` imports are removed. `CommutatorSelection`
imports `Mathlib.Tactic.NoncommRing` directly; the other tactics used by the
unchanged scripts are supplied by the retained mathematical imports. This
keeps the 54 proof modules at 5,343 lines without changing any declarations.
Four required mathematical imports are now explicit: complex norms, matrix
determinants, the finite-matrix inverse law, and the complex exponential
derivative. They were previously supplied indirectly by the tactic umbrella.
The exact external import closure is recorded in
`audit/import-closure-pass3.json`: 3,005 to 2,337 Mathlib modules, a reduction
of 668. The pinned external package remains unchanged; this measures which
Mathlib modules the proof package imports.

The final incremental rebuild starts from the independently compiled second
pass and rebuilds changed imports and their dependents, followed by a fresh
38-root axiom audit. A fresh compiled dependency scan and declaration
comparison are then run against the resulting modules.

## Fourth pass

Four repeated proof families are consolidated:

- `GlobalReturnSuccessor.state_ext` replaces the separate copies in
  `ActualSuccessorCovariance` and `ReproductiveSpecificationSymmetry`.
- `KernelSectionTransport.unitary_normSq` replaces the separate copies in
  `ActualSuccessorCovariance` and `SelectedGeneratorIdentification`.
- The existing general `GlobalReturnSuccessor.sectionTransport_inverse` is
  shared with `CompactReproductiveHilbert`, replacing its compact-only proof.
- `CommutatorSelection.pairBlock_mulVec` replaces the repeated two-dimensional
  calculation in `GlobalReturnSuccessor.pair_apply`.

There are 433 declarations and 5,304 lines across the same 54 proof modules.
The 38 paper check roots and their source statements are unchanged. Whole
structures remain intact. This pass changes proof references and helper
placement; its preservation audit records those transformations explicitly
rather than claiming that every proof body remains textually unchanged.

The copied project is rebuilt incrementally, the 38 axiom checks are freshly
compiled, and the compiled dependency graph is regenerated after the build.

## Removed branches

The copy omits the unrelated C7/exhaustion and recursive boundary-response
research, alternative dimension and determinant-flow routes, unused
presentation/operator extension helpers, unused quaternionic/octonionic
candidate variants, phase-character obstructions, and unused convenience
corollaries. The active exclusion, selection, compact-dual, kernel covariance,
recursive closure, and Hamiltonian proof chains remain.

The opaque interface structures in `Closure` and `Analytic` are preserved.
Their unused auxiliary results are removed. `KernelCarriage` and
`RecursiveResponse` ceased contributing declarations and were removed after
switching consumers to the needed `Closure` or `History` imports.

## Elaboration repairs

Narrowing imports exposed three dependencies formerly supplied indirectly:

- `KernelPhaseConnection` directly imports the derivative-of-star API.
- `HamiltonianReturn` directly imports matrix norms and Hermitian matrices.
- `KernelReturnRigidity` uses the elaborator's existing
  `backward.isDefEq.respectTransparency false` setting so its unchanged
  simplification scripts unfold the restricted real scalar action.

These are import/elaboration changes. The retained theorem statements and
proof scripts are unchanged. The build starts without the copy's old local
build cache, and the repaired modules and dependents are rebuilt before the
final 38 axiom reports are accepted.

## Audit records

- `audit/constant-dependencies-pass1-full.json`: compiled dependency evidence
  from the first reduced package, used to identify unnecessary declarations.
- `audit/constant-dependencies-pass4.json`: the final compiled dependency
  closure after proof deduplication.
- `audit/deduplication-pass4.json`: precise helper moves, removed duplicates,
  and changed consumers.
- `audit/import_closure_audit.py`: reproducible external import comparison.
- `declaration-preservation.json`: unified final source comparison, covering
  all 54 modules and all 433 declarations with recorded refactorings.
- `audit/audit_declaration_preservation.py`: reproducible source audit.
- `reduction.json`: final module and import closure, removed files, and counts.
- `original-to-reduced.patch`: the complete diff for retained original files.
- `source/paper-claims.json`: unchanged paper roots and coverage boundaries.
- `verification/`: final build and axiom audit evidence.

The manuscript's metric, curvature, volume, and full section-Hamiltonian
calculations are distinguished from the formalized endpoints in the source
README and claim map. Pruning does not expand the scope of those endpoints.
