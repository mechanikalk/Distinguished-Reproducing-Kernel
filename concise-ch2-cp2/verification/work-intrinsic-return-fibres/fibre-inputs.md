# Quadrance test and its inputs

The [test](ReturnFibreQuad.lean) evaluates two compact quadrances against the old one. The definitions below are obtained by traversing types and values, starting at `fr_peak`. The equivalence theorems apply on the geometric charts specified in their statements. An empty axiom list does not discharge a theorem argument.

The complete dependency list has 73 entries including 32 project definitions. Long names are shortened here for readability. See [the audit](fibre-audit.json) for full names.

## fr_peak

`ReturnFibreQuad` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → Prop
fun {X} K e f o x y => ∃ j, fr_split K e f o x y j ∧ ∀ (z k : X), fr_split K e f o x z k →
  NormBelow (Links K) e f j k → k = j
```

## fr_split

`ReturnFibreQuad` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} K e f o x y j => ∃ u w v m, ReadQ K o x u ∧ ReadQ K o y w ∧ ReadQ K y x v ∧ Times (Links
  K) e f w v m ∧ Plus (Links K) e f w v j ∧ Plus (Links K) e f u m j
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## Distance

`NativeGenerationMeasure` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y q => ∃ t, Measure Q e s x y q t
```

## Measure

`NativeGenerationMeasure` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → X → Prop
fun {X} Q e s x y q t => ∃ u v d a b c, form Q e s x x u ∧ form Q e s y y v ∧ times Q e u v d ∧
  ¬Origin Q d ∧ form Q e s x y a ∧ form Q e s y x b ∧ times Q e a b c ∧ times Q e t d c ∧ plus Q e
  t q e
```

## ReadQ

`NativeGenerationState` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K x y q => ∃ o e, ConstantRow K o e ∧ Distance (TableEdges K) e true x y q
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

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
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

## SquareValue

`NativeAntipodeRepresent` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f a => ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a
```

## form

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y z => ∃ a, pairing Q e x y a ∧ if s = true then plus Q e e a z else minus Q e e a
  z
```

## minus

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => plus Q e y z x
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

## times

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectiveTimes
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

## ProjectiveTimes

`NativeFrameDilation` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ ∃ T, Dilation Q T ∧ T e x ∧ T y
  z
```

## NegativeEdges

`NativeSeedCubeNegative` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => have R := KernelEdges K; ∃ o u, Origin R o ∧ IntrinsicSum R x u o ∧ R u y
```

## Pole

`NativeSeedCubeRecovery` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∃ o a, ConstantRow K o a ∧ KernelEdges K a a
```

## TableEdges

`NativeSeedCubeRecovery` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => Pole K ∧ NegativeEdges K x y ∨ ¬Pole K ∧ KernelEdges K x y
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
* `Bool` · inductive in `Init.Prelude`
* `Bool.casesOn` · definition in `Init.Prelude`
* `Bool.decEq` · definition in `Init.Prelude`
* `Bool.decEq.match_1` · definition in `Init.Prelude`
* `Bool.false` · constructor in `Init.Prelude`
* `Bool.noConfusion` · definition in `Init.Prelude`
* `Bool.noConfusionType` · definition in `Init.Prelude`
* `Bool.rec` · recursor in `Init.Prelude`
* `Bool.true` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation` · inductive in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk` · constructor in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum` · inductive in `NativeFrameTranslateProbe`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk` · constructor in `NativeFrameTranslateProbe`
* `Decidable` · inductive in `Init.Prelude`
* `Decidable.casesOn` · definition in `Init.Prelude`
* `Decidable.isFalse` · constructor in `Init.Prelude`
* `Decidable.isTrue` · constructor in `Init.Prelude`
* `Decidable.rec` · recursor in `Init.Prelude`
* `DecidableEq` · definition in `Init.Prelude`
* `Eq` · inductive in `Init.Prelude`
* `Eq.ndrec` · definition in `Init.Prelude`
* `Eq.rec` · recursor in `Init.Prelude`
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
* `PUnit` · inductive in `Init.Prelude`
* `PUnit.unit` · constructor in `Init.Prelude`
* `Unit` · definition in `Init.Prelude`
* `Unit.unit` · definition in `Init.Prelude`
* `instDecidableEqBool` · definition in `Init.Prelude`
* `ite` · definition in `Init.Prelude`
* `rfl` · definition in `Init.Prelude`
