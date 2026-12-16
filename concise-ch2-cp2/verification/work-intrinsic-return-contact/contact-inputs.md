# Incidence inputs for the local return

Lean follows both types and values from `ct_input`. The resulting 34 declarations include core logic. Here are the 16 project definitions and the two structure constructors. These tests take an incidence relation and two marks. Long namespaces are shortened. The complete names and dependency types appear in [contact-audit.json](contact-audit.json).

## ct_input

`ReturnContactMarked` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ e ≠ o ∧ ge_shift Q e o ∧ ct_paths Q e o ∧ ∀ (x :
  X), ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

## ct_paths

`ReturnContactPath` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ ∃ U V D S W z b, sc_pair Q U V ∧ sc_pair Q D D
  ∧ sc_run Q e S W ∧ U e z ∧ V b z ∧ W D b a ∧ S a ∧ (∀ (x : X), S x → Radial Q a x) ∧ ge_cross Q
  e (Chain (Chain U (Reverse V)) (W D)) (Chain (Chain V (Reverse U)) (W D))
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Chain

`NativeStateSymmetryGroup` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} D M x z => ∃ y, D x y ∧ M y z
```

## ge_cross

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e D T => ∀ (M N : X → X → Prop), sc_pair Q M N → ∃ x y v w t, Q e x ∧ M e y ∧ D y v ∧ T
  x w ∧ N w t ∧ Q v t
```

## ge_shift

`ReturnGeoShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ (∀ (t : X), sx_quiet Q e t → (∃ x,
  Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t) ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## sc_pair

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
```

## sc_run

`SymmetryCoreRun` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop
fun {X} Q e S W => ∀ (P : (X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop), (P (sx_quiet Q e)
  fun M => M) → (∀ (A : X → Prop) (B : (X → X → Prop) → X → X → Prop), P A B → P (sx_next Q A) fun
  M => Chain (B M) M) → P S W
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

## Reverse

`NativeProfileBridge` · definition

```lean
{X Y : Type} → (X → Y → Prop) → Y → X → Prop
fun {X Y} G y x => G x y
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

`NativeProfileBridge` · inductive

```lean
{X Y : Type} → (X → X → Prop) → (Y → Y → Prop) → (X → Y → Prop) → Prop
```

## Bridge.mk

`NativeProfileBridge` · constructor

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

## Generation.Parallel

`NativeGenerationShiftCore` · inductive

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

## Generation.Parallel.mk

`NativeGenerationShiftCore` · constructor

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```
