# Projective recovery from the labelled comparison table

This is a separate Lean development. It imports the reviewed native
[chart development](../work-native-rechart/README.md). All new builds and
evidence stay in this directory. The entry point is
[NativeFactorsDual.lean](NativeFactorsDual.lean).

**Result.** On a plane satisfying the joint incidence tests in
`FactorGeometry`, contact transport reproduces the whole incidence relation.
It yields compact quadrance and spread for every pair and the opposite
measurements on their precise domain. Scalar arithmetic already works at
this stage. A bound on a single row of the returned table then forces
commutation. Either surviving compact measurement graph recovers the
labelled table and its arithmetic. [Proof guide](factors.md)

## Where to look

| Question | Lean source |
|---|---|
| Which tests on comparisons are still needed? | [Strip](NativeFactorsStrip.lean), [Geometry](NativeFactorsGeometry.lean) |
| How is the first-order action recovered? | [Lift](NativeFactorsLift.lean), [Direction](NativeFactorsDirection.lean), [Area](NativeFactorsArea.lean) |
| Why do zero labels exactly reproduce contact? | [Rank](NativeFactorsRank.lean), [Regular](NativeFactorsRegular.lean), [Sample](NativeFactorsSample.lean) |
| Which measurements and laws precede commutation? | [Arithmetic](NativeFactorsArithmetic.lean) |
| Why does a bounded row force commutation? | [Seed](NativeFactorsSeed.lean), [Pass](NativeFactorsPass.lean) |
| What happens after two passes? | [Fixed](NativeFactorsFixed.lean), [Settle](NativeFactorsSettle.lean) |
| How is one graph enough? | [Measure](NativeFactorsMeasure.lean), [Return](NativeFactorsReturn.lean), [Operations](NativeFactorsOperations.lean) |
| Which results are carried at supported levels? | [State](NativeFactorsState.lean), [Report](NativeFactorsReport.lean), [Solution](NativeFactorsSolution.lean) |

## Reproduce the audit

Use the local Lean 4.29.1 toolchain and the pinned sibling directories.
From this directory run

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command recompiles these 37 mathematical modules in an empty
temporary directory with warnings treated as errors. It resolves previous
modules from the pinned build and regenerates both inventories. The
separate kernel replays start at trust level zero with no imported
declarations. Each submits a dependency closure to Lean's kernel.

| Scope | Count |
|---|---:|
| New explicit theorems | 147 |
| Explicit theorems with a named axiom dependency | 0 |
| Owned declarations including generated items | 267 |
| Theorem declarations including generated items | 198 |
| Explicit proofs without a dependency on Nat | 136 |
| Explicit proofs without Bool, Nat, Int or List | 46 |
| Declarations submitted for all explicit proofs | 8,654 |
| Additional recursors generated for that replay | 194 |

[Theorem inventory](theorems.json) lists source locations, statements and
axiom reports. [Boundary checks](check_boundary.py) verify the dependencies
of intermediate results. [Progress and open obligations](foundation-progress.json)
separates input conditions from proved results. The numbers above are local
to this extension. The native import graph contains no Mathlib or Drk.
The replay checks these terms in Lean's type theory. It does not derive
that type theory, assert consistency of its checker, or prove global
existence and uniqueness of the complex compact dual.
