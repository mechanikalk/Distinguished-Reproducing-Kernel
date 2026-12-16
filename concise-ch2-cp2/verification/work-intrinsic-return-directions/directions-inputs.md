# The fixed direction test

The [restricted test](ReturnDirectionTurns.lean#L63) uses the ternary table, its incidence relation, and the effect of relabelling rows and columns separately. The [equivalence to full growth](ReturnDirectionTurns.lean#L86) needs the table to return. The [unmarked condition](ReturnDirectionFixed.lean#L40) spells out that separate input.

These names and definition bodies come from tracing types and values starting at `dr_test`. The [audit](directions-audit.json) also traces `dr_pair`, `dr_law`, `dr_spectral`, `dr_pairing` and the kernel selection theorems.

## dr_test

`ReturnDirectionTurns` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∀ (M N : X → X → Prop), dr_action K M N → dr_turn (Links K) M → dr_invariant (Links
  K) M
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## KernelEdges

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Covers

`NativeStateSymmetryRelation` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} D => (∀ (x : X), ∃ y, D x y) ∧ ∀ (y : X), ∃ x, D x y
```

## dr_action

`ReturnDirectionTurns` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} K M N => Covers M ∧ Covers N ∧ ∀ {x y u v z : X}, M x u → N y v → K x y z → K u v z
```

## dr_invariant

`ReturnDirectionEigen` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, ¬Origin Q x ∧ M x y ∧ Aligned Q x y
```

## dr_turn

`ReturnDirectionTurns` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => (∃ x y, ¬Origin Q x ∧ M x y ∧ ¬Aligned Q x y) ∧ ∀ {x y z : X}, M x y → M y z →
  Aligned Q x z
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## SameRow

`NativePolarNames` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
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

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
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
