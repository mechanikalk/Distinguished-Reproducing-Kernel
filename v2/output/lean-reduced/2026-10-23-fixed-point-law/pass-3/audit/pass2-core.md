# Second-pass core-interface reduction

Only the copied package was changed. The 38 paper roots' compiled dependency
set is `../audit/required-names.json`. No build was run by this subtask.
All 24 retained declaration statements and bodies were verified as exact
comment/whitespace-normalized substrings of the original research sources.
The retained structures are whole and retain every original field.

| Module | Original lines | Retained lines |
|---|---:|---:|
| `Analytic` | 132 | 45 |
| `Closure` | 169 | 87 |
| `History` | 136 | 45 |
| `KernelCarriage` | 144 | 5 |
| `RecursiveResponse` | 293 | 5 |
| `CarriedKernelConvolution` | 109 | 94 |

- `Analytic` retains the entire `Presentations` structure, `StableAt`, and
  `Realizes`. Unused integral-realization and ancillary limit audit results
  are removed together with their RKHS/L2 imports.
- `Closure` retains the entire `ClosureProposal`, `AdmittedDomain`, and
  `ReproductiveBranch` structures, plus the successor, exact-return,
  transition, and reproduction definitions and two required successor lemmas.
- `History` retains `orbit`, `produced_transition`, `orbit_admitted`, and
  `orbit_output`. The separate finite-chain construction and unused image
  equality are removed.
- `CarriedKernelConvolution` retains its exact original constructor and all
  seven declarations required to derive reproduction from an admitted
  transition. Its unused `KernelCarriage` supplier and branch convenience
  theorem are removed; it imports `Closure` directly.
- No declarations from `KernelCarriage` or the derivative/variation module
  `RecursiveResponse` occur in the dependency set. They are temporarily thin
  compatibility imports of `Closure` and `History`, respectively. The root
  pass can update remaining copy-local imports and remove these two stubs.

The final shared closure must also discard the unused
`SpecificationSymmetry` helper branch before compiling: its unretained
`stable_output_fixed` theorem references the removed `stable_unique` lemma.
No root theorem relies on that branch. Transitive Mathlib imports may require
explicit replacements during the merged build; such import repairs do not
change retained mathematical premises or proof bodies.
