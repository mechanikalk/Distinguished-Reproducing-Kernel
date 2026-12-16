# Native nontriviality and conditional halving

The unchanged native checker now accepts a proof that existence of a nonzero
scalar-pair point implies `1 != 0`, and hence `(1,1) != (0,0)`. Composing this
proof with the existing conditional halving proof yields:

```
anisotropy -> (exists x, x != (0,0)) -> additive halving commuting with J
```

The construction is explicit proof data. If `1 = 0`, the existing scalar ideal
rule proves each coordinate `x = x * (1 - 0) = 0`; product extensionality makes
every point zero, contradicting the existential witness. Equality substitution
and projection show that a zero diagonal would force `1 = 0`. No inference
rule, normalization procedure, or old source file changes.

The four modules provide the raw certificate, exact semantics, exact numeric
formula/proof coding, and membership in the unchanged execution datum. All
four first strict builds passed using pinned Lean 4.29.1 and `-o` only. The raw
and code source-import closures use `Init` alone externally. All seven raw
acceptance/well-formedness theorems, four code theorems, and six exact meaning
theorems have empty printed axiom sets. Four semantic consequences and nine
membership/history theorems retain `Classical.choice`, `Quot.sound`, and
`propext`. The report covers all 30 explicitly written theorems, rather than an
all-owned declaration audit.

Anisotropy and nonzero-point existence remain explicit antecedents. The point
carrier is still the existing scalar-pair product, and soundness retains its
complex interpretation. Source admission remains explicit. The halving witness
still uses the existing inverse syntax; the separately proved literal
incidence construction has not been substituted into this native witness.
Neither a complete scalar field nor uniqueness of a primitive whole-datum
realization is established here.

`source-cohort.json`, `public-theorem-axioms.json`, and `scope.json` record the
exact source/artifact/build and theorem scope. Each build directory preserves
its command, source snapshot, selected import pins, log, and terminal result.
The main `Joint` library and all upstream frozen packages remain unchanged.
