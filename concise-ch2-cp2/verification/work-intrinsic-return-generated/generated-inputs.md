# Comparing the generated parts of two lines

The [comparison](ReturnGeneratedRigidity.lean#L49) requires a relation between the generated parts of two lines, total in both directions and carrying addition and multiplication. Its existence, uniqueness and consequences for both kernel tables are proved in this package. The formulas below come from the [dependency audit](generated-audit.json).

## ge_match

`ReturnGeneratedRigidity` · definition

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → (X → Y → Prop) → Prop
fun {X Y} Q e f o R E F O T => cx_ring Q e f R E F (cb_constructible Q e f o) (cb_constructible R
  E F O) T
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

## cx_ring

`ReturnScalarBase` · definition

```lean
{X Y : Type} → (X → X → Prop) → X → X → (Y → Y → Prop) → Y → Y → (X → Prop) → (Y → Prop) → (X → Y
  → Prop) → Prop
fun {X Y} Q e f R E F U V T => (∀ {x : X} {y : Y}, T x y → U x ∧ V y) ∧ (∀ (x : X), U x → ∃ y, T x
  y) ∧ (∀ (y : Y), V y → ∃ x, T x y) ∧ ir_carry T (Plus Q e f) (Plus R E F) ∧ ir_carry T (Times Q
  e f) (Times R E F)
```

## ir_carry

`IntrinsicRowsCarryBase` · definition

```lean
{X Y : Type} → (X → Y → Prop) → (X → X → X → Prop) → (Y → Y → Y → Prop) → Prop
fun {X Y} G K L => ∀ {x y z : X} {u v w : Y}, G x u → G y v → G z w → (K x y z ↔ L u v w)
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
