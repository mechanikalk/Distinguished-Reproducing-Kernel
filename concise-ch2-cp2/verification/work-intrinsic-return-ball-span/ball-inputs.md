# Inputs of the range and generation tests

The [half-plane test](ReturnBallBase.lean#L47) uses the recovered self-adjoint order. This lists all dependencies of the five range and generation definitions in the [dependency audit](ball-audit.json). The proofs of their properties use more resources.

## bs_six

`ReturnBallDifference` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → Prop) → X → Prop
fun {X} Q e U x => ∃ a b, bs_second Q e U a ∧ bs_second Q e U b ∧ plus Q e a x b
```

## IntrinsicSum

`NativeFrameTranslateProbe` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
```

## ContactUnit

`NativeStateSymmetryInversion` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q a => ∃ D b, Turn Q D ∧ D a b ∧ Q a b
```

## bs_axis

`ReturnBallBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → X → Prop
fun {X} Q e L d => ∃ x y, Radial Q e x ∧ Radial Q e y ∧ UnitInterior Q x ∧ UnitInterior Q y ∧ L x
  y d
```

## bs_half

`ReturnBallBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f t => ∃ u b, Adjoint Q e f t u ∧ Plus Q e f t u b ∧ NormLess Q e e b
```

## bs_open

`ReturnBallBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → Prop
fun {X} Q L d => ∃ x y, UnitInterior Q x ∧ UnitInterior Q y ∧ L x y d
```

## bs_second

`ReturnBallDifference` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → Prop) → X → Prop
fun {X} Q e U x => ∃ i j k l m, U i ∧ U j ∧ U k ∧ plus Q e i l j ∧ plus Q e j m k ∧ plus Q e l x m
```

## NormLess

`NativeNormLocate` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => NormTest Q e x y ∧ x ≠ y
```

## NormTest

`NativeUnitCompare` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => ∃ z r, pairing Q e z z r ∧ plus Q e x r y
```

## Turn

`NativeStateSymmetryInversion` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧ (∀ (x y z : X), D x y → D y z → SameRow
  Q x z) ∧ ¬∀ (x y : X), D x y → SameRow Q x y
```

## UnitInterior

`NativeUnitInterior` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q x => ∃ y, ContactUnit Q y ∧ ¬SameRow Q x y ∧ (Origin Q x ∨ Same Q x x y)
```

## pairing

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectivePairing
```

## plus

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectivePlus
```

## ProjectivePairing

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e z ∧ ∀ (s v : X), ProjectiveScale Q e s y v → (Q z s ↔ Q x v)
```

## ProjectivePlus

`NativeFrameProjective` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z
```

## ProjectiveScale

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ ∃ T w, Dilation Q T ∧ T e x ∧ T y w ∧ SameRow Q w z
```

## SameRow

`NativePolarNames` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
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

## Origin

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} P x => ∀ (y : X), ¬P x y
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

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation` · inductive in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk` · constructor in `NativeFrameDilation`

```lean
∀ {X : Type} {Q T : X → X → Prop}, (∀ (x : X), ∃ y, T x y) → (∀ {x y : X}, T x y → Radial Q x y) →
  (∀ {k x y u v : X}, ¬Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v) → Dilation Q T
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```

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
* `Ne` · definition in `Init.Core`
* `Not` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
