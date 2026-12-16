# The row construction and its inputs

The [operation](ReturnShiftTest.lean) reads one table and selects a new table from its outputs. The definitions below are obtained by traversing types and values, starting at `sh_table`. The equivalence theorems apply on the geometric charts specified in their statements. An empty axiom list does not discharge a theorem argument.

The complete dependency list has 25 entries including 10 project definitions. Long names are shortened here for readability. See [the audit](shift-audit.json) for full names.

## sh_table

`ReturnShiftTest` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K x y z => (∃ a b, K a b z) ∧ ∀ (w : X), Links K z w ↔ sh_probe K x y w
```

## sh_probe

`ReturnShiftTest` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K x y w => have Q := Links K; (∃ a t, sh_keep Q x y a ∧ K a y t ∧ Q t w) ∧ ∃ b u, sh_keep
  Q y x b ∧ K x b u ∧ Q u w
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## IntrinsicSum

`NativeFrameTranslateProbe` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

## KernelEdges

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

## sh_keep

`ReturnShiftTest` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y a => ∀ (v w : X), Q x v → IntrinsicSum Q y v w → Q a w
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## Origin

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} P x => ∀ (y : X), ¬P x y
```

## Radial

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

## Same

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum` · inductive in `NativeFrameTranslateProbe`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk` · constructor in `NativeFrameTranslateProbe`

```lean
∀ {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}, (∀ (x y : X), ∃ z, T x y z) → (∀ {o : X},
  Origin Q o → ∀ (x : X), T o x x ∧ T x o x) → (∀ {k x u y v z w : X}, ¬Origin Q k → Same Q k x u
  → Same Q k y v → T x y z → T u v w → Same Q k z w) → ProbeSum Q T
```

* `Eq` · inductive in `Init.Prelude`
* `Eq.refl` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `False` · inductive in `Init.Prelude`
* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Not` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
