# Definitions reached by the growth and comparison test

The [test](ReturnCompareBase.lean#L74) takes a single ternary table. Here are all definitions reachable from the statement of rv_return in the [dependency audit](comparison-audit.json). The proofs of its characterizations use more resources.

## rv_return

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∀ (S : X → X → Prop), rv_growth K S → (∃ b, rv_top K (rv_seen K S) b) → rv_reply K
  (rv_seen K S)
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## rv_growth

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop
fun {X} K S => (∀ (i : X), rv_tick K i → ∃ x, S i x ∧ rv_top K (S i) x) ∧ (∀ (i j : X), rv_tick K
  i → K i i j → ∀ (x : X), S i x → S j x) ∧ ∀ (i j : X), rv_tick K i → K i i j → ∃ x, S j x ∧ ∀ (y
  : X), S i y → ¬Precedes K x y
```

## rv_reply

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → Prop) → Prop
fun {X} K U => ∃ x, ∀ (b : X), Precedes K x b ↔ rv_top K U b
```

## rv_seen

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → X → Prop
fun {X} K S x => ∃ i, rv_tick K i ∧ S i x
```

## rv_tick

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → Prop
fun {X} K i => ∀ (V : X → Prop), (∀ (o e : X), ConstantRow K o e → V e) → (∀ (x y : X), V x → K x
  x y → V y) → V i
```

## rv_top

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → Prop) → X → Prop
fun {X} K U b => ∀ (x : X), U x → Precedes K x b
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
* `False` · inductive in `Init.Prelude`
* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Not` · definition in `Init.Prelude`
