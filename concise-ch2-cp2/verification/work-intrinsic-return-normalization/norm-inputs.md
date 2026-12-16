# The binary tests expanded

Lean follows both types and values from `nr_axis_datum`. The resulting 32 declarations include core logic. Below are all 14 definitions and two structures with their constructor signatures. The other 14 declarations are core logic. Long namespaces are shortened for display. The complete names and dependency types appear in [norm-audit.json](norm-audit.json).

## nr_axis_datum

`ReturnNormAxisBase` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => (∀ (x y : X), Q x y → Q y x) ∧ ∃ e o A, e ≠ o ∧ ge_shift Q e o ∧ nr_axis_test Q e o A
  ∧ ∀ (x : X), ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ nr_axis_cross Q A D D
```

## nr_axis_test

`ReturnNormAxisBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → ((X → X → Prop) → (X → X → Prop) → Prop) → Prop
fun {X} Q e o A => ∀ (a : X), Radial Q e a → a = o ∨ ∃ M N S, A M N ∧ sc_pair Q M N ∧
  nr_axis_cross Q A M N ∧ ge_walk Q e M S a ∧ S a ∧ ∀ (x : X), S x → Radial Q a x
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## ge_shift

`ReturnGeoShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ (∀ (t : X), sx_quiet Q e t → (∃ x,
  Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t) ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## ge_walk

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e M S a => ∀ (P : (X → Prop) → X → Prop), (∀ (x : X), M e x → P (sx_quiet Q e) x) → (∀
  (A : X → Prop) (x y : X), P A x → M x y → P (sx_next Q A) y) → P S a
```

## nr_axis_cross

`ReturnNormAxisBase` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → (X → X → Prop) → Prop) → (X → X → Prop) → (X → X →
  Prop) → Prop
fun {X} Q A D T => ∀ (M N : X → X → Prop), A M N → ∃ x y z v w t, Q x y ∧ M x z ∧ D z v ∧ T y w ∧
  N w t ∧ Q v t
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

## Bridge

`NativeProfileBridge` · constructor signature

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

## Parallel

`NativeGenerationShiftCore` · constructor signature

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```
