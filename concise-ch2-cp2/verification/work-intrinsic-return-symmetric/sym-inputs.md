# The table test expanded

Lean follows both types and values from `sy_table`. The resulting 9 declarations include core logic. Here are the 2 project definitions. Only conjunction, disjunction, implication and quantification are used alongside the table. Long namespaces are shortened. The complete names and dependency types appear in [sym-audit.json](sym-audit.json).

## sy_table

`ReturnSymTable` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∃ o e, (∀ (x : X), K o x e) ∧ sy_cube_columns K e o
```

## sy_cube_columns

`ReturnSymCubeOnly` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e o => ∃ h j, K h e j ∧ K j e o ∧ ∀ (x d : X), K x e d → K e x d → ∃ a s t u v, K a e s
  ∧ K e a t ∧ K s t u ∧ K d e u ∧ K s s v ∧ (K d e v ∨ K d j v)
```
