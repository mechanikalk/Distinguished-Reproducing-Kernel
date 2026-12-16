# The binary tests expanded

Lean follows both types and values from `br_datum`. The resulting 66 declarations include core logic. Below are all 42 definitions and the signatures of five structures, each with one constructor. The other 14 declarations are core logic. Long namespaces are shortened for display. The complete names and dependency types appear in [binary-audit.json](binary-audit.json).

## br_datum

`BinaryReturnDatum` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e f o, br_law Q e f o ∧ rl_round Q e o
```

## br_law

`BinaryReturnLaw` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f o => have A := br_table Q e f o; Equivalent Q (Links A) ∧ (∀ (x : X), (∃ y, A x x y)
  ∧ ¬A x x x) ∧ rl_patch Q e f
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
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

## KernelEdges

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Finished

`NativeSightScan` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → Prop) → Prop
fun {X} Q G => ∀ (D : X → X → Prop), G D → ∀ (x y : X), D x y → SameRow Q x y ∧ ¬x ≠ y
```

## HalfTurn

`NativeStateSymmetryTurn` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ D, Turn Q D ∧ D x y
```

## Inspect

`NativeWholeTrace` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → Prop) → (X → X → X → X → Prop) → X → X → X → ((X →
  X → Prop) → Prop) → X → X → Prop
fun {X} Q G A e o t F x u => ∀ (P : ((X → X → Prop) → Prop) → X → X → Prop), P G o t → (∀ (H : (X
  → X → Prop) → Prop) (a b y v : X), P H a b → Reach G e y → Reversible Q H y → A a y b v → P
  (Stabilize H y) y v) → P F x u
```

## br_axis

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∃ a, Radial Q e a ∧ SameProbes Q x e a e
```

## br_entry

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o x y b => ∃ a M, Radial Q e a ∧ rl_seen Q x y a e ∧ Slide Q f M ∧ M o e ∧ M a b
```

## br_projection

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o x y u v => ∃ a b c, ShiftEntry Q e f o x y a ∧ ShiftEntry Q e f o y y b ∧ Radial Q
  e u ∧ Radial Q e v ∧ PointScale Q e o a u c ∧ PointScale Q e o b v c
```

## br_stop

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f o t => ∃ u F x, Inspect Q (ProbeSymmetry Q) (br_trip Q e f o) e o t F x u ∧ Finished
  Q F ∧ SameRow Q u e
```

## br_table

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o x y z => br_axis Q e x ∧ br_axis Q e y ∧ ∃ h t b, br_entry Q e f o e e h ∧ br_stop
  Q e f o t ∧ br_entry Q e f o x y b ∧ PencilTrack Q e f o b h z t
```

## br_trip

`BinaryReturnTable` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o x y u z => ∃ v, br_projection Q e f o x y u v ∧ br_projection Q e f o y x v z
```

## rl_pair

`RelationalRead` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → SameProbes Q x
  y u v ∧ SameProbes Q y x v u
```

## rl_patch

`RelationalPatch` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e f => ∀ (x : X), Q e x → ∃ a b, ∀ (y : X), Q e y ∨ y = f → (∃ p, SameProbes Q p a y e ∧
  SameProbes Q p b y f ∧ ∀ (w : X), Q e w → rl_seen Q p a w e → rl_seen Q p b w f → SameRow Q w y)
  ∧ ∀ (z : X), Q e z ∨ z = f → ∃ u v, SameProbes Q y a u e ∧ SameProbes Q y b u f ∧ SameProbes Q z
  a v e ∧ SameProbes Q z b v f ∧ SameProbes Q y z u v ∧ (y = x → Aligned Q e u)
```

## rl_round

`RelationalRound` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ ∃ z, ∀ (b : X), (∃ M N, rl_pair Q M N ∧ M e z ∧
  M z b) ↔ b = a
```

## rl_seen

`RelationalPatch` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q x y u v => ∀ (M N : X → X → Prop), rl_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## PencilColumn

`NativePencilMotions` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q o x y u => ∃ w, (w = o ∨ ∃ M, Parallel Q M ∧ M o o ∧ M y w) ∧ PointShift Q o x w u
```

## PencilPanel

`NativePencilPanels` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o a b c d => ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧
  Grid Q e f o d v ∧ PencilPath Q o x y u v
```

## PencilPath

`NativePencilMotions` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} Q o x y u v => ∀ (S : X → X → Prop), PencilStable Q o S → S x y → S u v
```

## PencilStable

`NativePencilMotions` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q o S => (∀ (x y u : X), PencilColumn Q o x y u → S x y → S u y) ∧ (∀ (x y v : X),
  PencilColumn Q o y x v → S x y → S x v) ∧ ∀ (x y : X), S x x → S y y
```

## PencilTrack

`NativePencilPanels` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o b h z t => ∀ (P : X → X → Prop), P e e → (∀ (x y u v : X), P x y → PencilPanel Q e
  f o x b u e → PencilPanel Q e f o y h v e → P u v) → P z t
```

## PointScale

`NativeRechartMoves` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} Q e o a x y => a = o ∧ y = o ∨ ∃ M, Parallel Q M ∧ M o o ∧ M e a ∧ M x y
```

## PointShift

`NativeRechartMoves` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q o a x y => ∃ k M, ¬Origin Q k ∧ AlongPencil Q k M ∧ M o a ∧ M x y
```

## ProbeSymmetry

`NativeTriangleMotion` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v
  → SameProbes Q x y u v
```

## Reach

`NativeWholeTrace` · definition

```lean
{X : Type} → ((X → X → Prop) → Prop) → X → X → Prop
fun {X} G e x => ∃ D, G D ∧ D e x
```

## Reversible

`NativeWholeTrace` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → Prop) → X → Prop
fun {X} Q G y => ∃ D z, G D ∧ D y z ∧ HalfTurn Q y z
```

## ShiftEntry

`NativeCompleteEntry` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o x y b => ∃ a M, Radial Q e a ∧ SameProbes Q x y a e ∧ Slide Q f M ∧ M o e ∧ M a b
```

## Stabilize

`NativeWholeTrace` · definition

```lean
{X : Type} → ((X → X → Prop) → Prop) → X → (X → X → Prop) → Prop
fun {X} G y D => G D ∧ D y y
```

## Turn

`NativeStateSymmetryInversion` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧ (∀ (x y z : X), D x y → D y z → SameRow
  Q x z) ∧ ¬∀ (x y : X), D x y → SameRow Q x y
```

## Equivalent

`NativeSeedCubeEquivalent` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q R => ∀ (x y : X), Q x y ↔ R x y
```

## SameRow

`NativePolarNames` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

## Corner

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

## Grid

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b z => Radial P e a ∧ Radial P e b ∧ Same P e a z ∧ ∃ d w, Corner P e f d ∧ Radial
  P d w ∧ Same P e b w ∧ Same P f z w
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

## Slide

`NativeGenerationShiftCore` · constructor signature

```lean
∀ {X : Type} {Q : X → X → Prop} {k : X} {M : X → X → Prop}, Parallel Q M → (∀ {x y : X}, M x y →
  Same Q k x y) → Slide Q k M
```

## AlongPencil

`NativeTranslationCancel` · constructor signature

```lean
∀ {X : Type} {Q : X → X → Prop} {f : X} {D : X → X → Prop}, RespectsPencils Q D → (∀ {x y : X}, D
  x y → Same Q f x y) → AlongPencil Q f D
```

## RespectsPencils

`NativeTranslationTest` · constructor signature

```lean
∀ {X : Type} {Q D : X → X → Prop}, (∀ (x : X), ∃ y, D x y) → (∀ {k x y u v : X}, ¬Origin Q k →
  Same Q k x y → D x u → D y v → Same Q k u v) → RespectsPencils Q D
```
