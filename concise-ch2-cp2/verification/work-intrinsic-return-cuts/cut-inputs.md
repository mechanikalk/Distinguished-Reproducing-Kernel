# Kernel selection test and its inputs

The [test](ReturnCutSelection.lean) checks the survey, orbit return and two product identities. The definitions below are obtained by traversing types and values, starting at `kc_trial`. The equivalence theorems apply on the geometric charts specified in their statements. An empty axiom list does not discharge a theorem argument.

The complete dependency list has 75 entries including 43 project definitions. Long names are shortened here for readability. See [the audit](cut-audit.json) for full names.

## kc_trial

`ReturnCutSelection` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → X → X → X → Prop
fun {X} K L e f o => SurveyInput (KernelEdges K) K e f o ∧ OrbitReturn (KernelEdges K) K e f o ∧
  kc_product K L e o
```

## kc_product

`ReturnCutProduct` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → X → X → Prop
fun {X} K L e o => (∀ (x y : X), ∃ z, L x y z) ∧ ∀ (x y z : X), L x y z → ∃ a d u, IntrinsicSum
  (Links K) x a o ∧ K a y d ∧ times (Links K) e d z u ∧ times (Links K) e u d d ∧ times (Links K)
  e u z z
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
```

## PreservesProbes

`NativeGenerationProbes` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} Q K => ∀ (x y u v : X), SameProbes Q x y u v → ∀ (z : X), K x y z ↔ K u v z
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

## IntrinsicSum

`NativeFrameTranslateProbe` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

## KeepsLabels

`NativeFrameTable` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop
fun {X} K S => ∀ {x y u v : X}, S x u → S y v → ∀ (z : X), K x y z ↔ K u v z
```

## KernelEdges

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

## ExchangeAxes

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e f => ∃ S, Bridge Q Q S ∧ S e f ∧ S f e ∧ ∀ {k x : X}, Corner Q e f k → Radial Q k x →
  S x x
```

## AlongColumn

`NativeShearBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y u => ∃ a w, ProjectiveScale Q e a y w ∧ IntrinsicSum Q x w u
```

## BackProjection

`NativeCompleteProjection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o x y u z => ∃ v, RowProjection Q e f o x y u v ∧ RowProjection Q e f o y x v z
```

## Exhausted

`NativeCompleteWalk` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → Prop
fun {X} Q W => ∀ (z : X), W z → Origin Q z
```

## FullWalk

`NativeCompleteWalk` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → (X → X → X → X → Prop) → X → X → X → Prop
fun {X} Q B A o t u => ∃ W x, Walk Q B A o t W x u ∧ Exhausted Q W
```

## LabelOrbit

`NativeCompleteOrbit` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e x => ∃ D, Transport K D ∧ D e x
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## MovesInto

`NativeCompleteMotions` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → Prop
fun {X} Q K e => ∀ (x : X), ∃ D y, Transport K D ∧ Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧ ∀ (z :
  X), D z y → ¬x ≠ z
```

## NearRun

`NativeCompleteEnvelopeBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → (X → X → Prop) → X → X → Prop
fun {X} Q K e f o M h t => Slide Q f M ∧ M o e ∧ M e h ∧ PanelTrack Q e f o h h t t ∧ ∀ (x b : X),
  Radial Q e x → M x b → ∀ (z : X), OriginReading K o x z ↔ PanelTrack Q e f o b h z t
```

## OffsetAt

`NativeRechartAtlas` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o y v w => PointShift Q o y v w ∧ (Radial Q e y → ∃ M, AlongPencil Q f M ∧ M o y ∧ M
  v w)
```

## OrbitReturn

`NativeCompleteLoop` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → Prop
fun {X} Q K e f o => ∃ x t u, LabelOrbit K e x ∧ K x x t ∧ FullWalk Q (LabelOrbit K e)
  (BackProjection Q e f o) o t u ∧ ConstantRow K o u
```

## OriginReading

`NativeHomogeneousRead` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K o x z => (∃ v, ConstantRow K o v) ∧ ∀ (v : X), ConstantRow K o v → K x v z
```

## PanelMove

`NativeHomogeneousBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o a b c d => ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧
  Grid Q e f o d v ∧ ShearPath Q e x y u v
```

## PanelTrack

`NativeHomogeneousTrackBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o b h z t => ∀ (P : X → X → Prop), P e e → (∀ (x y u v : X), P x y → PanelMove Q e f
  o x b u e → PanelMove Q e f o y h v e → P u v) → P z t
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

## RowChart

`NativeRechartAtlas` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o x y u => ∀ (w : X), ∃ v, OffsetAt Q e f o y v w ∧ (Q x w ↔ Q u v)
```

## RowFactor

`NativeRechartFactor` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f o x y a => Origin Q x ∧ a = e ∨ Q x y ∧ a = o ∨ ¬Origin Q x ∧ ∃ u, RowChart Q e f o
  x y u ∧ PointScale Q e o a u x
```

## RowProjection

`NativeCompleteProjection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} Q e f o x y u v => ∃ m n w, RowFactor Q e f o x y m ∧ RowFactor Q e f o y y n ∧ Radial Q e
  u ∧ Radial Q e v ∧ PointScale Q e o m u w ∧ PointScale Q e o n v w
```

## SectionMotion

`NativeIntrinsicTestNormalize` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e o x => ∃ M y, Parallel Q M ∧ M o o ∧ M y x ∧ Same Q e e y ∧ ∀ (a b : X), M e a → M e b
  → a = b
```

## ShearPath

`NativeHomogeneousBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} Q e x y u v => ∀ (S : X → X → Prop), ShearTest Q e S → S x y → S u v
```

## SurveyInput

`NativeCompleteInput` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → Prop
fun {X} Q K e f o => (∀ (x y : X), KernelEdges K x y → Q x y) ∧ Origin Q o ∧ (∀ (x y : X), Radial
  Q e x → Q x y → Q y x) ∧ TwoSections Q e f o ∧ ExchangeAxes Q e f ∧ MovesInto Q K e ∧
  PreservesProbes Q K ∧ ∃ M h t, NearRun Q K e f o M h t
```

## TwoSections

`NativeIntrinsicTestNormalize` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e f o => (∀ (x : X), Same Q e o x ∨ SectionMotion Q e o x) ∧ (∀ (x : X), Same Q f o x →
  (Same Q e o x → x = o) ∧ (Same Q e e x → x = e)) ∧ ∀ (x y : X), Radial Q e x → Radial Q f y → ¬Q
  x y
```

## Walk

`NativeCompleteWalk` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → (X → X → X → X → Prop) → X → X → (X → Prop) → X → X →
  Prop
fun {X} Q B A o t W x u => ∀ (R : (X → Prop) → X → X → Prop), R (fun x => True) o t → (∀ (U : X →
  Prop) (y v z w : X), R U y v → U z → B z → A y z v w → R (fun k => U k ∧ Same Q z o k) z w) → R
  W x u
```

## Transport

`NativePencilOrbitData` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop
fun {X} K S => (∀ (x : X), ∃ u, S x u) ∧ (∀ (u : X), ∃ x, S x u) ∧ KeepsLabels K S
```

## times

`NativeFrameCalculus` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} => ProjectiveTimes
```

## ProjectiveScale

`NativeFrameProjectivePair` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ ∃ T w, Dilation Q T ∧ T e x ∧ T y w ∧ SameRow Q w z
```

## ProjectiveTimes

`NativeFrameDilation` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e x y z => Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ ∃ T, Dilation Q T ∧ T e x ∧ T y
  z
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

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge` · inductive in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk` · constructor in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation` · inductive in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk` · constructor in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide.mk` · constructor in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil` · inductive in `NativeTranslationCancel`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.mk` · constructor in `NativeTranslationCancel`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils` · inductive in `NativeTranslationTest`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils.mk` · constructor in `NativeTranslationTest`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearTest` · inductive in `NativeHomogeneousBase`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearTest.mk` · constructor in `NativeHomogeneousBase`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum` · inductive in `NativeFrameTranslateProbe`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk` · constructor in `NativeFrameTranslateProbe`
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
* `True` · inductive in `Init.Prelude`
* `True.intro` · constructor in `Init.Prelude`
