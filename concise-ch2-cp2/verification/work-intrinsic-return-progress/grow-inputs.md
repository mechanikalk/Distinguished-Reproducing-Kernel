# Inputs to the simultaneous return condition

The [condition](ReturnGrowReturn.lean#L45) uses one displacement on a binary relation. The definitions below are obtained by traversing types and values, starting at `gr_return`. The paired motions, contact alternatives, angular walks and crosses all have content. An empty axiom list does not discharge a theorem argument.

The complete dependency list has 32 entries including 15 project definitions. Long names are shortened here for readability. See [the audit](grow-audit.json) for full names.

## gr_return

`ReturnGrowReturn` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => gr_base Q e o M ∧ ∀ (x : X), Radial Q e x → ∃ y, M x y ∧ ¬SameRow Q x y
```

## gr_base

`ReturnGrowReturn` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ ge_axis Q e o ∧ (∀ (x : X), ∃
  y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ ∃ f y D, ¬Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q
  D ∧ D f y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## ex_shift

`ReturnExcProjection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## ge_axis

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ ∃ M N S, sc_pair Q M N ∧ ge_cross Q e M N ∧
  ge_walk Q e M S a ∧ S a ∧ ∀ (x : X), S x → Radial Q a x
```

## ge_cross

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e D T => ∀ (M N : X → X → Prop), sc_pair Q M N → ∃ x y v w t, Q e x ∧ M e y ∧ D y v ∧ T
  x w ∧ N w t ∧ Q v t
```

## ge_walk

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e M S a => ∀ (P : (X → Prop) → X → Prop), (∀ (x : X), M e x → P (sx_quiet Q e) x) → (∀
  (A : X → Prop) (x y : X), P A x → M x y → P (sx_next Q A) y) → P S a
```

## sc_pair

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
```

## sx_next

`SymmetryTrackLayer` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q S z => ∃ y, ¬Origin Q y ∧ S y ∧ sx_quiet Q y z
```

## sx_quiet

`SymmetryTrackHidden` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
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
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge` · inductive in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk` · constructor in `NativeProfileBridge`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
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
