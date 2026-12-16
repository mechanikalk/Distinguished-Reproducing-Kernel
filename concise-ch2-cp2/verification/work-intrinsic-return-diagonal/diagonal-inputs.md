# Incidence inputs for evaluation with a common unit

Lean follows both types and values from `dg_base`. The resulting 32 declarations include core logic. Here are the 16 project definitions and the type and constructor of the parallel motion structure. The two marks are parameters shared by its clauses. Long namespaces are shortened. The complete names and dependency types appear in [diagonal-audit.json](diagonal-audit.json).

## dg_base

`ReturnDiagonalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => sc_base Q e o ∧ (∀ (x : X), sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ sc_read
  Q e o fun M => M
```

## sc_base

`SymmetryCoreBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧ (∀ (x : X),
  ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ ∀ (x : X), (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet
  Q e x
```

## Thin

`NativeDirectionPanel` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ {x y : X}, SameRow Q x y → ¬x ≠ y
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

## sc_read

`SymmetryCoreRun` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → ((X → X → Prop) → X → X → Prop) → Prop
fun {X} Q e o W => ∀ (a : X), Radial Q e a → a = o ∨ ∃ M N, sc_pair Q M N ∧ ∀ (U V : X → X →
  Prop), sc_pair Q U V → ∀ (b : X), U a b ↔ ∃ t v, U e t ∧ W M t v ∧ SameRow Q v b
```

## sc_shift

`SymmetryCoreShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ ∀ (x : X), ∃ T y, Parallel Q T ∧ T
  o x ∧ T e y ∧ M x y
```

## sc_turn

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v
  → ∀ (M N : X → X → Prop), sc_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)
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

`NativeGenerationShiftCore` · inductive

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

## Parallel.mk

`NativeGenerationShiftCore` · constructor

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```
