# Input to the comparison test

The new test on a ternary table unfolds to one project definition. It is applied to a table that already satisfies `WholeComparison`. The equivalence with a metric extension and the earlier datum uses this geometric setting. The [inventory](calibration-inventory.md) gives the hypotheses of each theorem. Full names and dependency types are in [calibration-audit.json](calibration-audit.json).

## Table condition

```lean
fun {X} K => ∃ o e, (∀ (x : X), K o x e) ∧ ∀ (x d a b : X), K x x d → x ≠ o → ∃ y t u, y ≠ a ∧ y ≠
  b ∧ K y x t ∧ K y y t ∧ K t t u ∧ K d e u
```

## Lean dependencies

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Eq` · inductive in `Init.Prelude`
* `Eq.refl` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `False` · inductive in `Init.Prelude`
* `Ne` · definition in `Init.Core`
* `Not` · definition in `Init.Prelude`

## Geometric reading

The second definition abbreviates two comparisons and equality of their measured spreads. Its type and value depend on 64 declarations including core logic. The [cell equivalence](ReturnCalLabel.lean#L50) removes the spread formula for each endpoint.
