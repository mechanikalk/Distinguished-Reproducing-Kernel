# Inputs of the comparison states and their operations

The [product](ReturnProdBase.lean#L51) uses the recovered self-adjoint order. This lists all dependencies of the six arithmetic and diagonal definitions in the [dependency audit](product-audit.json). The proofs of their properties use more resources.

## pm_mul

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V => mc_hull Q e f (pm_raw Q e f o U V)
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

## lub_upper

`ReturnCompletionBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U b => Adjoint Q e f b b ∧ ∀ (x : X), U x → NormBelow Q e f x b
```

## mc_hull

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U x => Adjoint Q e f x x ∧ ∀ (b : X), lub_upper Q e f U b → NormBelow Q e f x b
```

## mc_point

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => NormBelow Q e f z x
```

## mc_pos

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → Prop
fun {X} Q e f o U => mc_state Q e f U ∧ U o
```

## mc_state

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => (∃ x, U x) ∧ (∃ b, lub_upper Q e f U b) ∧ ∀ (x : X), U x ↔ mc_hull Q e f U x
```

## mc_sum

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f U V => mc_hull Q e f fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z
```

## pm_channels

`ReturnProdRadius` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → (X → Prop) → (X → Prop) → (X →
  Prop) → Prop
fun {X} Q e f o V U W A B => mc_pos Q e f o V ∧ mc_pos Q e f o U ∧ mc_pos Q e f o W ∧ mc_pos Q e f
  o A ∧ mc_pos Q e f o B ∧ pm_live Q e o W ∧ (∀ (x : X), mc_sum Q e f (mc_point Q e f e) A x ↔ U
  x) ∧ (∀ (x : X), mc_sum Q e f W B x ↔ mc_point Q e f e x) ∧ (∀ (x : X), pm_mul Q e f o U W x ↔
  mc_point Q e f e x) ∧ (∀ (x : X), pm_third Q e f o U x ↔ V x) ∧ ∀ (x : X), pm_mul Q e f o
  (pm_third Q e f o W) V x ↔ mc_point Q e f e x
```

## pm_live

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e o U => ∃ x, U x ∧ NormLess Q e o x
```

## pm_raw

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V z => ∃ x y, U x ∧ NormBelow Q e f o x ∧ V y ∧ NormBelow Q e f o y ∧ Times Q e
  f x y z
```

## pm_reciprocal

`ReturnProdInverse` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → X → Prop
fun {X} Q e f o U y => Adjoint Q e f y y ∧ ∀ (x t : X), U x → NormLess Q e o x → Times Q e f x t e
  → NormBelow Q e f y t
```

## pm_third

`ReturnProdRadius` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → X → Prop
fun {X} Q e f o U => pm_mul Q e f o (pm_mul Q e f o U U) U
```

## NormBelow

`NativeUnitOrder` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x y => ∃ r, SquareValue Q e f r ∧ Plus Q e f x r y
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

## SquareValue

`NativeAntipodeRepresent` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f a => ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a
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

## Times

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => ∃ z w, Grid P e f a c z ∧ Grid P e f e b w ∧ Radial P w z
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
