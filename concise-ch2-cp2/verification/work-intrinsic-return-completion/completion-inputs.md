# The restricted least upper bound test

The [criterion](ReturnCompletionDecided.lean#L48) quantifies over subsets of the generated line with a proof of membership or nonmembership for each generated scalar. The upper bound may be anywhere on the self-adjoint line. The following definitions come from the [dependency audit](completion-audit.json).

## lub_decided

`ReturnCompletionDecided` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f o => ∀ (U : X → Prop), (∀ (x : X), U x → cb_constructible Q e f o x) → (∀ (x : X),
  cb_constructible Q e f o x → U x ∨ ¬U x) → (∃ x, U x) → (∃ b, lub_upper Q e f U b) → ∃ a,
  lub_upper Q e f U a ∧ ∀ (b : X), lub_upper Q e f U b → NormBelow Q e f a b
```

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
```

## cb_constructible

`ReturnCubicGapAgreement` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f o x => ∀ (U : X → Prop), U o → U e → (∀ {a b c : X}, U a → U b → Plus Q e f a b c →
  U c) → (∀ {a b : X}, U a → Plus Q e f a b o → U b) → (∀ {a b c : X}, U a → U b → Times Q e f a b
  c → U c) → (∀ {a b : X}, U a → Times Q e f a b e → U b) → (∀ {a b : X}, U a → SquareValue Q e f
  b → Times Q e f b b a → U b) → U x
```

## lub_upper

`ReturnCompletionBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U b => Adjoint Q e f b b ∧ ∀ (x : X), U x → NormBelow Q e f x b
```

## NormBelow

`NativeUnitOrder` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x y => ∃ r, SquareValue Q e f r ∧ Plus Q e f x r y
```

## SquareValue

`NativeAntipodeRepresent` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f a => ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a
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
