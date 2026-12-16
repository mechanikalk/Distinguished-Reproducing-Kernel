# The binary tests expanded

Lean follows both types and values from `sx_datum`. The resulting 37 declarations include core logic. Below are all 19 definitions and the signatures of two structures, each with one constructor. The other 14 declarations are core logic. Long namespaces are shortened for display. The complete names and dependency types appear in [track-audit.json](track-audit.json).

## sx_datum

`SymmetryTrackPeriod` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o, sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o
```

## sx_env

`SymmetryTrackGlobal` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sx_step Q e o ∧ (∀ (x : X),
  ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧ ∀ (x : X), (∃ t, Radial Q e t ∧ Q x t) ∨
  sx_quiet Q e x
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

## SameProbes

`NativeGenerationProbesCore` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q x y u v => ∀ (D : X → X → Prop), Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## rl_pair

`RelationalRead` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → SameProbes Q x
  y u v ∧ SameProbes Q y x v u
```

## rl_round

`RelationalRound` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ ∃ z, ∀ (b : X), (∃ M N, rl_pair Q M N ∧ M e z ∧
  M z b) ↔ b = a
```

## sx_layer

`SymmetryTrackLayer` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → Prop) → Prop
fun {X} Q e S => ∀ (P : (X → Prop) → Prop), P (sx_quiet Q e) → (∀ (U : X → Prop), P U → P (sx_next
  Q U)) → P S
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

## sx_return

`SymmetryTrackLayer` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ S, sx_layer Q e S ∧ S e ∧ ∀ (x : X), S x → Aligned Q e x
```

## sx_step

`SymmetryTrackFill` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ M o e ∧ Q a e ∧ ∀ (k : X), sx_quiet Q e k → ¬Origin
  Q k → ∀ (x y : X), M x y → Same Q k x y
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

## ProbeSymmetry

`NativeTriangleMotion` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v
  → SameProbes Q x y u v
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

## Dilation

`NativeFrameDilation` · constructor signature

```lean
∀ {X : Type} {Q T : X → X → Prop}, (∀ (x : X), ∃ y, T x y) → (∀ {x y : X}, T x y → Radial Q x y) →
  (∀ {k x y u v : X}, ¬Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v) → Dilation Q T
```

## Parallel

`NativeGenerationShiftCore` · constructor signature

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```
