# Observation on the incidence graph

Lean follows both types and values from `ro_law`. The resulting 20 declarations include core logic. Here are the 7 project definitions. The only external argument is the binary relation. Long namespaces are shortened. The complete names and dependency types appear in [orbit-audit.json](orbit-audit.json).

## ro_law

`ReturnOrbitObserve` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (S : X → Prop), ro_blind Q S → ∀ (M N : X → X → Prop), sc_pair Q M N → ∀ (x y : X),
  M x y → S x → S y
```

## ro_blind

`ReturnOrbitObserve` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → Prop
fun {X} Q S => ∀ (M N : X → X → Prop), sc_pair Q M N → ∀ (x : X), (∃ y, M x y ∧ S y) ↔ ∃ z, M z x
  ∧ S z
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## sc_pair

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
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

## Radial

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```
