# Constructions from the unit

The [closure test](ReturnSubplaneClosure.lean#L49) describes a predicate on the point set. The proof quantifies over all predicates passing this test. It derives the least one and checks which outputs it must contain. This is separate from asserting that the whole plane is generated. The following definitions are from the [dependency audit](subplane-audit.json).

## gp_closed

`ReturnSubplaneClosure` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → Prop
fun {X} Q e f o U => U e ∧ (∀ {a b c : X}, U a → U b → Plus Q e f a b c → U c) ∧ (∀ {a b : X}, U a
  → Plus Q e f a b o → U b) ∧ (∀ {a b c : X}, U a → U b → Times Q e f a b c → U c) ∧ (∀ {a b : X},
  U a → Times Q e f a b e → U b) ∧ (∀ {a b : X}, U a → Times Q e f b b a → U b) ∧ ∀ {a b z : X}, U
  a → U b → Grid Q e f a b z → U z
```

## Corner

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

## Grid

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b z => Radial P e a ∧ Radial P e b ∧ Same P e a z ∧ ∃ d w, Corner P e f d ∧ Radial
  P d w ∧ Same P e b w ∧ Same P f z w
```

## Plus

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => Radial P e c ∧ ∃ z d, Grid P e f a b z ∧ Corner P e f d ∧ Same P d z c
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

## Times

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => ∃ z w, Grid P e f a c z ∧ Grid P e f e b w ∧ Radial P w z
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
