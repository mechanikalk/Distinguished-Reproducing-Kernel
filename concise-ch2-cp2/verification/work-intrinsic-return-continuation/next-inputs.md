# The table test expanded

Lean follows both types and values from `nx_return`. The resulting 9 declarations include core logic. Here are the 2 project definitions. Only conjunction, disjunction, implication and quantification are used alongside the table. Long namespaces are shortened. The complete names and dependency types appear in [next-audit.json](next-audit.json).

## nx_return

`ReturnNextLaw` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} K L => ∀ (x y : X), (∃ a b, K a b x ∨ L a b x) → (∃ c d, K c d y ∨ L c d y) → ∃ u v, (∃ a
  b, K a b u ∧ K b a v ∨ L a b u ∧ L b a v) ∧ nx_echo K x y u v ∧ nx_echo L x y u v
```

## nx_echo

`ReturnNextEcho` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K x y u v => ∃ z, K x y z ∧ (K u v z ∨ K v u z)
```
