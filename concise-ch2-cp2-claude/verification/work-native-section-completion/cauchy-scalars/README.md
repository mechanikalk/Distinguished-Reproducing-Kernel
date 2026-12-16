# Concrete Gaussian-rational Cauchy quotient

These four modules construct a carrier from Gaussian-rational sequences. They import no Mathlib or Drk modules. The definitions use rational epsilon bounds on the **squared** complex modulus.

- `NativeCauchyScalars` defines Cauchy sequences and asymptotic equivalence, proves equivalence and faithful constants, and derives a global bound for every Cauchy sequence from its tail and finite prefix.
- `NativeCauchyScalarOperations` proves that termwise addition, negation, conjugation and multiplication preserve the relevant properties. Multiplication uses the derived bounds, with an explicit rational tolerance.
- `NativeCauchyScalarQuotient` takes the actual quotient of Cauchy sequences by that equivalence. It descends the operations, embeds the Gaussian-rational field faithfully, and proves the commutative-ring and conjugation laws, nontriviality, and an imaginary unit squaring to minus one.
- `NativeCauchyScalarRing` assembles the proved laws into Lean's `Grind.CommRing`, constructs powers and natural/integer casts, and derives characteristic zero.

The `CompletedScalar` name indicates the intended completion construction. **These four modules do not yet prove completeness, define a quotient metric, or assert a field inverse.** The separate inverse package supplies the inverse construction. No whole-datum uniqueness or canonical identification with all complex numbers follows from this package.

`summary.json` records strict Lean 4.29.1 builds and the complete module-owned builtin-axiom inventory, including generated helpers. These counts are declaration counts, not counts of independent mathematical assertions. The only allowed transitive axioms are the measured Lean standard axioms `propext`, `Quot.sound`, and `Classical.choice`. This bounded inventory is not a new full dependency-graph or imported artifact-forest audit.

All proof sources, artifacts, selected build snapshots, commands, direct dependency hashes and logs are pinned. Earlier failed strict attempts are retained. Prior frozen work and the original `v2` source tree are untouched.
