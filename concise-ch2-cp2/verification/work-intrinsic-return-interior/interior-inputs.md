# The comparison test on compact outputs

The [copying condition](ReturnInteriorRead.lean#L66) and its radius relation use only entries of the table, quantifiers, implication and conjunction. The proof that this selects the stronger class of solutions requires a returning table. That separate input is present in [the equivalence](ReturnInteriorFixed.lean#L55).

These names and definition bodies come from tracing types and values, starting at `it_copy`. The [audit](interior-audit.json) also lists the dependencies of `it_patch`, `it_law`, `it_run` and the principal theorems.

## it_copy

`ReturnInteriorRead` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∀ (x y z w u v b : X), K x y u → K z w v → Precedes K u b → Precedes K v b → ∃ a h s
  t c, K a h s ∧ K h a t ∧ K s t c ∧ K u v c ∧ Precedes K s b
```

## Precedes

`RangeRows` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ a b u v, K x x a ∧ K y y b ∧ K u u a ∧ K v v b ∧ K u v a
```

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
