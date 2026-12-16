# The binary tests expanded

Lean follows both types and values from `rb_datum`. The resulting 30 declarations include core logic. Below are all 15 definitions and one structure with its constructor signature. The other 13 declarations are core logic. Long namespaces are shortened for display. The complete names and dependency types appear in [basis-audit.json](basis-audit.json).

## rb_datum

`ReturnBasisCriterion` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => (¬∀ (x : X), ∃ y, Radial Q x y ∧ Q y y) ∧ ∃ e o, rb_constraints Q e o
```

## rb_constraints

`ReturnBasisConditions` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧ ∀ (x : X), ∃ y
  D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧ ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## rb_local

`ReturnBasisWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a b : X), Radial Q e a → Radial Q e b → a = o ∨ b = o ∨ ∃ M N U V S z, sc_pair
  Q M N ∧ sc_pair Q U V ∧ U e b ∧ U a z ∧ rb_walk Q e b M S a z ∧ S a ∧ ∀ (x : X), S x → Radial Q
  a x
```

## rb_shift

`ReturnBasisShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ ∀ (t : X), sx_quiet Q e t → (∃ x, Q
  x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t
```

## rb_turn

`ReturnBasisTurn` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ (∀ {x y u v : X}, D x u → D y v
  → (Q x y ↔ Q u v)) ∧ ∀ (M N : X → X → Prop), sc_pair Q M N → ∀ (y v : X), D y v → ∃ w t, M y w ∧
  M v t ∧ D w t
```

## rb_walk

`ReturnBasisWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → Prop) → X → X → Prop
fun {X} Q e b M S a z => ∀ (P : (X → Prop) → X → X → Prop), (∀ (x y : X), M e x → M b y → P
  (sx_quiet Q e) x y) → (∀ (A : X → Prop) (x y u v : X), P A x y → M x u → M y v → P (sx_next Q A)
  u v) → P S a z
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

## Parallel

`NativeGenerationShiftCore` · constructor signature

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```
