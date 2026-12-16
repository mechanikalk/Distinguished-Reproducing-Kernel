# External dependencies of the replacement proofs

The [kernel report](helpers-audit.json) includes each complete declaration type in `types`, including the library entries listed here. Each source declaration has an individual dependency set in `paths`.

| Library | Definitions | Theorems | Inductives | Constructors | Recursors | Total |
|---|---:|---:|---:|---:|---:|---:|
| Batteries | 2 | 1 | 0 | 0 | 0 | 3 |
| Drk | 14 | 0 | 2 | 9 | 2 | 27 |
| Mathlib | 18 | 1 | 4 | 4 | 0 | 27 |

| Module | Kind | Constant |
|---|---|---|
| `Batteries.Data.Nat.Basic` | definition | `Nat.sqrt` |
| `Batteries.Data.Nat.Basic` | definition | `Nat.sqrt.iter` |
| `Batteries.Data.Nat.Basic` | theorem | `Nat.sqrt.iter._proof_1` |
| `Drk.Papers.Logicality.BoundedProofChecking` | definition | `Drk.Logicality.NativeArithmetic.boundedAt` |
| `Drk.Papers.Logicality.BoundedProofChecking` | definition | `Drk.Logicality.NativeArithmetic.lessAt` |
| `Drk.Papers.Logicality.NativeArithmetic` | constructor | `Drk.Logicality.NativeArithmetic.ATerm.lit` |
| `Drk.Papers.Logicality.NativeArithmetic` | constructor | `Drk.Logicality.NativeArithmetic.ATerm.plus` |
| `Drk.Papers.Logicality.NativeArithmetic` | constructor | `Drk.Logicality.NativeArithmetic.ATerm.ref` |
| `Drk.Papers.Logicality.NativeArithmetic` | constructor | `Drk.Logicality.NativeArithmetic.ATerm.times` |
| `Drk.Papers.Logicality.NativeArithmetic` | definition | `Drk.Logicality.NativeArithmetic.ATerm.below` |
| `Drk.Papers.Logicality.NativeArithmetic` | definition | `Drk.Logicality.NativeArithmetic.ATerm.brecOn` |
| `Drk.Papers.Logicality.NativeArithmetic` | definition | `Drk.Logicality.NativeArithmetic.ATerm.brecOn.go` |
| `Drk.Papers.Logicality.NativeArithmetic` | definition | `Drk.Logicality.NativeArithmetic.ATerm.casesOn` |
| `Drk.Papers.Logicality.NativeArithmetic` | inductive | `Drk.Logicality.NativeArithmetic.ATerm` |
| `Drk.Papers.Logicality.NativeArithmetic` | recursor | `Drk.Logicality.NativeArithmetic.ATerm.rec` |
| `Drk.Papers.Logicality.NativeExecution` | definition | `Drk.Logicality.NativeArithmetic.evalNumber` |
| `Drk.Papers.Logicality.NativeExecution` | definition | `Drk.Logicality.NativeArithmetic.evalNumber.match_1` |
| `Drk.Papers.Logicality.NativeQuantifiers` | constructor | `Drk.Logicality.NativeArithmetic.NFormula.conj` |
| `Drk.Papers.Logicality.NativeQuantifiers` | constructor | `Drk.Logicality.NativeArithmetic.NFormula.disj` |
| `Drk.Papers.Logicality.NativeQuantifiers` | constructor | `Drk.Logicality.NativeArithmetic.NFormula.equal` |
| `Drk.Papers.Logicality.NativeQuantifiers` | constructor | `Drk.Logicality.NativeArithmetic.NFormula.existsReg` |
| `Drk.Papers.Logicality.NativeQuantifiers` | constructor | `Drk.Logicality.NativeArithmetic.NFormula.neg` |
| `Drk.Papers.Logicality.NativeQuantifiers` | definition | `Drk.Logicality.NativeArithmetic.NFormula.below` |
| `Drk.Papers.Logicality.NativeQuantifiers` | definition | `Drk.Logicality.NativeArithmetic.NFormula.brecOn` |
| `Drk.Papers.Logicality.NativeQuantifiers` | definition | `Drk.Logicality.NativeArithmetic.NFormula.brecOn.go` |
| `Drk.Papers.Logicality.NativeQuantifiers` | definition | `Drk.Logicality.NativeArithmetic.NFormula.casesOn` |
| `Drk.Papers.Logicality.NativeQuantifiers` | inductive | `Drk.Logicality.NativeArithmetic.NFormula` |
| `Drk.Papers.Logicality.NativeQuantifiers` | recursor | `Drk.Logicality.NativeArithmetic.NFormula.rec` |
| `Drk.Papers.Logicality.TraceFormulaDerivations` | definition | `Drk.Logicality.NativeArithmetic.traceFormulaNodes` |
| `Drk.Papers.Logicality.TraceFormulaDerivations` | definition | `Drk.Logicality.NativeArithmetic.traceFormulaNodes.match_1` |
| `Mathlib.Data.Finite.Defs` | constructor | `Finite.intro` |
| `Mathlib.Data.Finite.Defs` | inductive | `Finite` |
| `Mathlib.Data.Nat.Init` | constructor | `Nat.AtLeastTwo.mk` |
| `Mathlib.Data.Nat.Init` | inductive | `Nat.AtLeastTwo` |
| `Mathlib.Data.Nat.Pairing` | definition | `Nat.unpair` |
| `Mathlib.Data.Set.Defs` | definition | `Set` |
| `Mathlib.Data.Set.Defs` | definition | `Set.Mem` |
| `Mathlib.Data.Set.Defs` | definition | `Set.insert` |
| `Mathlib.Data.Set.Defs` | definition | `Set.instEmptyCollection` |
| `Mathlib.Data.Set.Defs` | definition | `Set.instInsert` |
| `Mathlib.Data.Set.Defs` | definition | `Set.instMembership` |
| `Mathlib.Data.Set.Defs` | definition | `Set.instSingletonSet` |
| `Mathlib.Data.Set.Defs` | definition | `Set.instUnion` |
| `Mathlib.Data.Set.Defs` | definition | `Set.singleton` |
| `Mathlib.Data.Set.Defs` | definition | `Set.union` |
| `Mathlib.Data.Set.Defs` | definition | `setOf` |
| `Mathlib.Data.Set.Operations` | definition | `Set.instCompl` |
| `Mathlib.Data.Set.Operations` | definition | `Set.range` |
| `Mathlib.Logic.Equiv.Defs` | constructor | `Equiv.mk` |
| `Mathlib.Logic.Equiv.Defs` | definition | `Equiv.left_inv._autoParam` |
| `Mathlib.Logic.Equiv.Defs` | definition | `Equiv.refl` |
| `Mathlib.Logic.Equiv.Defs` | definition | `Equiv.right_inv._autoParam` |
| `Mathlib.Logic.Equiv.Defs` | inductive | `Equiv` |
| `Mathlib.Logic.Equiv.Defs` | theorem | `Equiv.refl._proof_1` |
| `Mathlib.Order.Notation` | constructor | `Compl.mk` |
| `Mathlib.Order.Notation` | definition | `Compl.compl` |
| `Mathlib.Order.Notation` | inductive | `Compl` |
