# Inputs of the comparison states and their operations

The [state](ReturnMacBase.lean#L51) uses the recovered self-adjoint order. These are the definitions reached by the ten local definitions in the [dependency audit](macneille-audit.json). The proofs of their properties use more resources.

## mc_state

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => (∃ x, U x) ∧ (∃ b, lub_upper Q e f U b) ∧ ∀ (x : X), U x ↔ mc_hull Q e f U x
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

## mc_cubes

`ReturnMacRootOrder` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → Prop
fun {X} Q e f o U V => ∀ (x a b : X), NormBelow Q e f o x → Times Q e f x x a → Times Q e f a x b
  → (U x ↔ V b)
```

## mc_hull

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
fun {X} Q e f U x => Adjoint Q e f x x ∧ ∀ (b : X), lub_upper Q e f U b → NormBelow Q e f x b
```

## mc_neg

`ReturnMacNeg` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → X → Prop
fun {X} Q e f o U x => ∃ b, lub_upper Q e f U b ∧ Plus Q e f x b o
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

## mc_profile

`ReturnMacProfile` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → (X → Prop) → (X → Prop) → Prop
fun {X} K e f A U => ∀ (x a : X), pairing (Links K) e x x a → (rv_top K A x ↔ lub_upper (Links K)
  e f U a)
```

## mc_real

`ReturnMacReal` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => ∃ z, Adjoint Q e f z z ∧ ∀ (a : X), U a ↔ mc_point Q e f z a
```

## mc_sum

`ReturnMacBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f U V => mc_hull Q e f fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z
```

## mc_twin

`ReturnMacTwin` · definition

```lean
{X Y : Type} → (X → Y → Prop) → (X → Prop) → (Y → Prop) → Prop
fun {X Y} T U V => ∀ (a : X) (b : Y), T a b → (U a ↔ V b)
```

## rv_top

`ReturnCompareBase` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → Prop) → X → Prop
fun {X} K U b => ∀ (x : X), U x → Precedes K x b
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## NormBelow

`NativeUnitOrder` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x y => ∃ r, SquareValue Q e f r ∧ Plus Q e f x r y
```

## Precedes

`RangeRows` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ a b u v, K x x a ∧ K y y b ∧ K u u a ∧ K v v b ∧ K u v a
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

## ProjectivePairing

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e z ∧ ∀ (s v : X), ProjectiveScale Q e s y v → (Q z s ↔ Q x v)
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
