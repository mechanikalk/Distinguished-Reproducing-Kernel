# Projective recovery and the returning symmetry

The [main proof](NativePolarReturnRecovery.lean) derives both compact measurements from a binary incidence relation satisfying a [motion test](NativePolarReturnTests.lean). Either measurement graph recovers the arithmetic, both signs on their respective domains, and the same symmetry on rows. [The guide](polar-return.md) explains the hypotheses, the two routes into the proof, and the scope of the conclusion.

This independent directory extends [the signed measurements checkpoint](../work-native-signed-measures/README.md). Earlier sources and artifacts stay in their own directories.

- [Returned laws](NativePolarReturnReturn.lean), [conditional report](NativePolarReturnReport.lean), [support](NativePolarReturnSolution.lean) and [entry point](NativePolarReturnDual.lean)
- [Hypotheses and open questions](foundation-progress.json), [statements](theorems.json), [dependency boundaries](boundary.json), [kernel replay](kernel-replay.json) and [checkpoint](checkpoint.json)

## Verification

Run these checks here on the recorded Lean 4.29.1 host. The rebuild compiles all 28 new modules in isolation using the pinned earlier modules. It regenerates the declaration and kernel inventories for exact comparison.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

All 228 owned declarations have empty axiom lists. Of the 171 theorem declarations, 140 are explicit source theorems. The native import inventory contains no Mathlib or Drk. Each replay begins with an empty environment, no imports and trust level zero.

| Family | Roots | Submitted declarations | Additional kernel recursors |
| --- | ---: | ---: | ---: |
| Images, readings and slide criteria | 6 | 30 | 9 |
| Response and corner criteria | 5 | 29 | 8 |
| Row enlargement and return graph | 2 | 30 | 8 |
| Selected geometric proofs | 8 | 276 | 9 |
| SlideTest, CornerTest and Reproducing | 3 | 43 | 10 |
| Direct mathematical results | 129 | 2993 | 65 |
| All public theorems | 140 | 7331 | 162 |

These families overlap. Among the public results, 129 avoid Nat, Int, List and the coverage and settling layer. Of those, 120 also avoid Bool. The signed metrics use a Boolean index. The supported book uses natural number indexing. The audit distinguishes the tests, the derived operations and the supported results.

The axiom checks cover Lean declarations. The kernel, inference rules, specified mathematical predicates, and hypotheses of each implication retain their ordinary roles.
