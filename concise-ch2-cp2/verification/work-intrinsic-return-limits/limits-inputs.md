# Global reproduction of increasing comparisons

The [test](ReturnLimitProfiles.lean#L50) asks for a single admissible value with all the upper comparisons of an increasing sequence of stages. These are the definitions from the [dependency audit](limits-audit.json).

## lim_table

`ReturnLimitProfiles` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → Prop
fun {X} K e => ∃ o, Origin (Links K) o ∧ lim_profile (Links K) e o
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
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

## lim_profile

`ReturnLimitProfiles` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (S : Nat → X → Prop), (∀ (n : Nat) (z : X), S n z → ∃ x, quadrance Q e true o x
  z) → (∀ (n : Nat), ∃ z, S n z ∧ ∀ (w : X), S n w → NormTest Q e w z) → (∀ (n : Nat) (z : X), S n
  z → S (n + 1) z) → (∀ (n : Nat), ∃ z, S (n + 1) z ∧ ∀ (w : X), S n w → ¬NormTest Q e z w) → ∃ a,
  lub_cap Q e o a ∧ ∀ (b : X), lub_cap Q e o b → (NormTest Q e a b ↔ ∀ (n : Nat) (z : X), S n z →
  NormTest Q e z b)
```

## lub_cap

`ReturnCompletionWindow` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e o z => (∃ x, quadrance Q e true o x z) ∨ NormTest Q e e z ∧ NormTest Q e z e
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## NormTest

`NativeUnitCompare` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => ∃ z r, pairing Q e z z r ∧ plus Q e x r y
```

## denom

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y z => ∃ a, form Q e s x x a ∧ ∃ b, form Q e s y y b ∧ times Q e a b z
```

## form

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y z => ∃ a, pairing Q e x y a ∧ if s = true then plus Q e e a z else minus Q e e a
  z
```

## inverse

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => times Q e x y e
```

## metric

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → X → Prop
fun {X} Q e s x y q t => ∃ d, denom Q e s x y d ∧ ∃ r, inverse Q e d r ∧ ∃ a, form Q e s x y a ∧ ∃
  b, star Q e a b ∧ ∃ c, times Q e a b c ∧ times Q e c r t ∧ minus Q e e t q
```

## minus

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => plus Q e y z x
```

## opposite

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => ∃ o, Origin Q o ∧ plus Q e x y o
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

## quadrance

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → Bool → X → X → X → Prop
fun {X} Q e s x y q => ∃ t, metric Q e s x y q t
```

## star

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e x y => Radial Q e x ∧ Radial Q e y ∧ ∀ (w : X), Radial Q e w → (Q w x ↔ ∃ c, times Q e
  w y c ∧ opposite Q e e c)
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

## Same

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## Other declarations

* `Add` · inductive in `Init.Prelude`
* `Add.add` · definition in `Init.Prelude`
* `Add.mk` · constructor in `Init.Prelude`

```lean
{α : Type u} → (α → α → α) → Add α
```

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
* `HAdd` · inductive in `Init.Prelude`
* `HAdd.hAdd` · definition in `Init.Prelude`
* `HAdd.mk` · constructor in `Init.Prelude`

```lean
{α : Type u} → {β : Type v} → {γ : outParam (Type w)} → (α → β → γ) → HAdd α β γ
```

* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Nat` · inductive in `Init.Prelude`
* `Nat.add` · definition in `Init.Prelude`
* `Nat.add.match_1` · definition in `Init.Prelude`
* `Nat.below` · definition in `Init.Prelude`
* `Nat.brecOn` · definition in `Init.Prelude`
* `Nat.brecOn.go` · definition in `Init.Prelude`
* `Nat.casesOn` · definition in `Init.Prelude`
* `Nat.rec` · recursor in `Init.Prelude`
* `Nat.succ` · constructor in `Init.Prelude`
* `Nat.zero` · constructor in `Init.Prelude`
* `Not` · definition in `Init.Prelude`
* `OfNat` · inductive in `Init.Prelude`
* `OfNat.mk` · constructor in `Init.Prelude`

```lean
{α : Type u} → {x : Nat} → α → OfNat α x
```

* `OfNat.ofNat` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
* `PProd` · inductive in `Init.Prelude`
* `PProd.mk` · constructor in `Init.Prelude`

```lean
{α : Sort u} → {β : Sort v} → α → β → α ×' β
```

* `PUnit` · inductive in `Init.Prelude`
* `PUnit.unit` · constructor in `Init.Prelude`
* `Unit` · definition in `Init.Prelude`
* `Unit.unit` · definition in `Init.Prelude`
* `instAddNat` · definition in `Init.Prelude`
* `instDecidableEqBool` · definition in `Init.Prelude`
* `instHAdd` · definition in `Init.Prelude`
* `instOfNatNat` · definition in `Init.Prelude`
* `ite` · definition in `Init.Prelude`
* `outParam` · definition in `Init.Prelude`
* `rfl` · definition in `Init.Prelude`
