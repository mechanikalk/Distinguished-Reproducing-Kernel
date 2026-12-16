# What the finite and global tests use

The [incidence test](ReturnHalfBridge.lean#L104) takes a binary relation. The [column test](ReturnHalfFinite.lean#L54) uses finite requests on the two output tables. The [separation tests](ReturnHalfBase.lean#L51) compare possible common points. These are their definitions from the [dependency audit](halving-audit.json).

## hr_incident

`ReturnHalfBridge` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ a o, DistinctAxis Q a ∧ po_unit_row Q a ∧ Origin (po_core Q) o ∧ hr_hit (po_core Q)
  a o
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

## DistinctAxis

`NativeStateSymmetryAcross` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ {x y : X}, Radial Q e x → SameRow Q y x → y = x
```

## dy_chain

`ReturnBisectChain` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o D => D o e ∧ (∀ (a b : X), D a b → NormTest Q e o a ∧ NormTest Q e a b ∧ NormTest Q
  e b e) ∧ (∀ (a b u v : X), D a b → D u v → NormTest Q e a u ∧ NormTest Q e v b ∨ NormTest Q e u
  a ∧ NormTest Q e b v) ∧ ∀ (a b : X), D a b → ∃ u v, D u v ∧ dy_step Q e a b u v
```

## dy_common

`ReturnBisectChain` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → X → Prop
fun {X} Q e D x => ∀ (a b : X), D a b → dy_in Q e a b x
```

## dy_in

`ReturnBisectBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e a b x => NormTest Q e a x ∧ NormTest Q e x b
```

## dy_mid

`ReturnBisectBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e a b m => ∃ d, plus Q e a d m ∧ plus Q e m d b
```

## dy_step

`ReturnBisectBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} Q e a b u v => ∃ m, dy_mid Q e a b m ∧ (u = a ∧ v = m ∨ u = m ∧ v = b)
```

## hr_finite

`ReturnHalfTests` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (D : X → X → Prop), dy_chain Q e o D → ∀ (x y : X), dy_common Q e D x → y ≠ x →
  ∃ a b, D a b ∧ ¬dy_in Q e a b y
```

## hr_hit

`ReturnHalfBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (D : X → X → Prop), dy_chain Q e o D → ∃ x, dy_common Q e D x
```

## hr_local

`ReturnHalfFinite` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} K L e D => ∀ (U : X × X → Prop), Batch U → (∀ (a b : X), U (a, b) → D a b) → ∃ c u v, K u
  e c ∧ L v e c ∧ ∀ (a b : X), U (a, b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b
```

## hr_return

`ReturnHalfFinite` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → X → X → Prop
fun {X} K L e o => ∀ (D : X → X → Prop), dy_chain (Links K) e o D → hr_local K L e D → ∃ c u v, K
  u e c ∧ L v e c ∧ dy_common (Links K) e D c
```

## hr_single

`ReturnHalfBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (D : X → X → Prop), dy_chain Q e o D → ∀ (x y : X), dy_common Q e D x →
  dy_common Q e D y → x = y
```

## po_core

`ReturnPolarityCore` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => (Q x y ∧ ∃ t, po_other Q t t) ∨ po_other Q x y ∧ ∃ t, Q t t
```

## po_flip

`ReturnPolarityBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => ∃ z, po_neg Q o y z ∧ Q x z
```

## po_neg

`ReturnPolarityBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => IntrinsicSum Q x y o
```

## po_other

`ReturnPolarityCore` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ o, Origin Q o ∧ po_flip Q o x y
```

## po_unit_row

`ReturnPolarityUnit` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q x => Q x x ∨ po_other Q x x
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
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

## Batch

`ReleaseBatch` · definition

```lean
{X : Type} → (X → Prop) → Prop
fun {X} S => ∃ U, (∀ (P : (X → Prop) → Prop), (P fun x => False) → (∀ (A : X → Prop) (a : X), P A
  → P fun b => A b ∨ b = a) → P U) ∧ ∀ (x : X), S x ↔ U x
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
* `Prod` · inductive in `Init.Prelude`
* `Prod.mk` · constructor in `Init.Prelude`

```lean
{α : Type u} → {β : Type v} → α → β → α × β
```

