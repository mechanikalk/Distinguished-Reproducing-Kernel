# Equivalence classes of symmetric tables

Lean follows both types and values from `mi_two`. The resulting 24 declarations include core logic. Here are the 9 project definitions and the full Bridge constructor. The only external argument is the binary relation. Long namespaces are shortened. The complete names and dependency types appear in [mid-audit.json](mid-audit.json).

## mi_two

`ReturnMidForms` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (M N T : X → X → Prop), sc_pair Q M (Reverse M) → sc_pair Q N (Reverse N) → sc_pair
  Q T (Reverse T) → mi_same Q M N ∨ mi_same Q N T ∨ mi_same Q T M
```

## mi_same

`ReturnMidForms` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => ∃ D, Bridge (ProbeHit Q M) (ProbeHit Q N) D
```

## ProbeHit

`NativeGenerationProbesCore` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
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

## Radial

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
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
