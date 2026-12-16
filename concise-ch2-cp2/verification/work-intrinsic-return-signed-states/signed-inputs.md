# Inputs of the signed product and comparison logic

The [signed product](ReturnSignedMaps.lean#L98) extends multiplication through differences. Here are all dependencies of the seven definitions in the [dependency audit](signed-audit.json). The proofs of their properties use more resources.

## sd_mul

`ReturnSignedMaps` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V => sd_extend Q e f o (fun A => sd_extend Q e f o (pm_mul Q e f o A) V) U
```

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
```

## lub_binary

`ReturnCompletionLogic` · definition

```lean
{X : Type} → X → X → Prop → X → Prop
fun {X} o a P x => x = o ∨ x = a ∧ P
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

## mc_real

`ReturnMacReal` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
fun {X} Q e f U => ∃ z, Adjoint Q e f z z ∧ ∀ (a : X), U a ↔ mc_point Q e f z a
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

## pm_mul

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V => mc_hull Q e f (pm_raw Q e f o U V)
```

## pm_raw

`ReturnProdBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o U V z => ∃ x y, U x ∧ NormBelow Q e f o x ∧ V y ∧ NormBelow Q e f o y ∧ Times Q e
  f x y z
```

## sd_bit

`ReturnSignedBit` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop → X → Prop
fun {X} Q e f o P => mc_hull Q e f (lub_binary o e P)
```

## sd_eq

`ReturnSignedBase` · definition

```lean
{X : Type} → (X → Prop) → (X → Prop) → Prop
fun {X} U V => ∀ (x : X), U x ↔ V x
```

## sd_extend

`ReturnSignedLift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → ((X → Prop) → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e f o G U x => ∃ A B, sd_rep Q e f o U A B ∧ mc_sum Q e f (G A) (mc_neg Q e f o (G B)) x
```

## sd_fixed

`ReturnSignedJoint` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f o => ∀ (U : X → Prop), mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → mc_real Q e
  f U
```

## sd_map

`ReturnSignedLift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → ((X → Prop) → Prop) → ((X → Prop) → X → Prop) → Prop
fun {X} Q e f D G => (∀ {U : X → Prop}, D U → mc_state Q e f (G U)) ∧ ∀ {U V W : X → Prop}, D U →
  D V → D W → sd_eq (mc_sum Q e f U V) W → sd_eq (mc_sum Q e f (G U) (G V)) (G W)
```

## sd_rep

`ReturnSignedSplit` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → Prop) → (X → Prop) → (X → Prop) → Prop
fun {X} Q e f o U A B => mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ sd_eq (mc_sum Q e f U B) A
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
