# Two full replies and their inputs

The [condition](ReturnKeepLoop.lean#L42) compares the links of three successive tables. The definitions below are obtained by traversing types and values, starting at `kp_loop`. The geometric requirements on the reply rule are visible in `FullReply`, `Trial` and the joint tests. An empty axiom list does not discharge a theorem argument.

The complete dependency list has 74 entries including 52 project definitions. Long names are shortened here for readability. See [the audit](keep-audit.json) for full names.

## kp_loop

`ReturnKeepLoop` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} K L A => FullReply K L ∧ FullReply L A ∧ Equivalent (Links K) (Links L) ∧ Equivalent
  (Links L) (Links A)
```

## FullReply

`NativeTotalCompare` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop
fun {X} K L => ∃ e f o, Trial K e f o ∧ Productive K e f o ∧ L = SaturatedRead K e f (JointRead K
  e f o)
```

## ConstantRow

`NativeCodeKernel` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x z => ∀ (y : X), K x y z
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

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Address

`NativeTotalCompare` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e x => ∃ a, SymmetryPairing K e x e a
```

## AxisOrbit

`NativeTotalBasis` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e o => (∀ (a : X), Aligned (Links K) e a → a = o ∨ Partner K e a) ∧ ∀ (a b : X), Partner
  K e a → Partner K e b → Radial (Links K) a b
```

## ChainAt

`NativeTotalOrbit` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K e f x u => ∀ (P : X → Prop), (∀ (a b : X), Variation K e f a b → P a → P b) → P x → P u
```

## CoLabel

`NativeRoleProfile` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∀ (a b : X), K a b x ↔ K a b y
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

## JointColumn

`NativeTotalTrack` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K o x y u => ∃ w, (w = o ∨ Partner K y w) ∧ PointShift (Links K) o x w u
```

## JointEntry

`NativeTotalTrip` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} K e f o x y b => ∃ a M, SymmetryPairing K e x y a ∧ Slide (Links K) f M ∧ M o e ∧ M a b
```

## JointPanel

`NativeTotalTrack` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} K e f o a b c d => have Q := Links K; ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧
  Grid Q e f c o u ∧ Grid Q e f o d v ∧ JointPath K o x y u v
```

## JointPath

`NativeTotalTrack` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → Prop
fun {X} K o x y u v => ∀ (S : X → X → Prop), JointStable K o S → S x y → S u v
```

## JointProjection

`NativeTotalTrip` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} K e f o x y u v => ∃ a b c, JointEntry K e f o x y a ∧ JointEntry K e f o y y b ∧
  SymmetryProduct K e o a u c ∧ SymmetryProduct K e o b v c
```

## JointRead

`NativeTotalCompare` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} K e f o x y z => Address K e x ∧ Address K e y ∧ ∃ h t b, JointEntry K e f o e e h ∧
  JointStop K e f o t ∧ JointEntry K e f o x y b ∧ JointTrack K e f o b h z t
```

## JointStable

`NativeTotalTrack` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} K o S => (∀ (x y u : X), JointColumn K o x y u → S x y → S u y) ∧ (∀ (x y v : X),
  JointColumn K o y x v → S x y → S x v) ∧ ∀ (x y : X), S x x → S y y
```

## JointStop

`NativeTotalTrip` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K e f o t => ∃ u F x, Scan (Links K) K (RoundTrip K e f o) e o t F x u ∧ Finished (Links
  K) F ∧ SameRow (Links K) u e
```

## JointTrack

`NativeTotalTrack` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} K e f o b h z t => ∀ (P : X → X → Prop), P e e → (∀ (x y u v : X), P x y → JointPanel K e
  f o x b u e → JointPanel K e f o y h v e → P u v) → P z t
```

## LabelOrbit

`NativeCompleteOrbit` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e x => ∃ D, Transport K D ∧ D e x
```

## LabelUse

`NativeRoleProfile` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → Prop
fun {X} K x => ∃ a b, K a b x
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

## LinkedPair

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} K M N => LineMotion (Links K) M ∧ LineMotion (Links K) N ∧ ∀ {x y u v : X}, M x u → N y v
  → ∀ (z : X), (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)
```

## Links

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

## Orient

`NativeTotalBasis` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → Prop
fun {X} K e => ∀ (x : X), ∃ y, LabelOrbit K x y ∧ Aligned (Links K) e y
```

## Partner

`NativeTotalBasis` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => ∃ M N, LinkedPair K M N ∧ M x y
```

## PointShift

`NativeRechartMoves` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q o a x y => ∃ k M, ¬Origin Q k ∧ AlongPencil Q k M ∧ M o a ∧ M x y
```

## Productive

`NativeTotalCompare` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K e f o => Populated (JointRead K e f o)
```

## QuietAt

`NativeWholePencil` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q x D => ∀ (u v : X), D u v → Same Q x u v
```

## Remain

`NativeWholeScan` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → Prop) → X → (X → X → Prop) → Prop
fun {X} Q G x D => G D ∧ QuietAt Q x D
```

## Reversible

`NativeWholeTrace` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → X → Prop) → Prop) → X → Prop
fun {X} Q G y => ∃ D z, G D ∧ D y z ∧ HalfTurn Q y z
```

## Role

`NativeRoleProfile` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K x y => x = y ∨ LabelUse K x ∧ CoLabel K x y
```

## RoundTrip

`NativeTotalTrip` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → X → X → Prop
fun {X} K e f o x y u z => ∃ v, JointProjection K e f o x y u v ∧ JointProjection K e f o y x v z
```

## SaturatedRead

`NativeTotalOrbit` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → (X → X → X → Prop) → X → X → X → Prop
fun {X} K e f L x y z => ∃ u v, ChainAt K e f x u ∧ ChainAt K e f y v ∧ L u v z
```

## Scan

`NativeWholeScan` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → (X → X → X → X → Prop) → X → X → X → ((X → X →
  Prop) → Prop) → X → X → Prop
fun {X} Q K A e o t F x u => ∀ (P : ((X → X → Prop) → Prop) → X → X → Prop), P (Transport K) o t →
  (∀ (H : (X → X → Prop) → Prop) (a b y v : X), P H a b → LabelOrbit K e y → Reversible Q H y → A
  a y b v → P (Remain Q H y) y v) → P F x u
```

## StableSwap

`NativeTotalBasis` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → Prop
fun {X} K e f => ∃ D, Transport K D ∧ D e f ∧ D f e ∧ ∀ (k j x y : X), ¬Origin (Links K) k → D k j
  → SameRow (Links K) k j → Partner K k x → D x y → SameRow (Links K) x y
```

## SymmetryPairing

`NativeTotalProduct` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K e x y z => Radial (Links K) e z ∧ ∀ (M N : X → X → Prop) (t u : X), LinkedPair K M N → M
  e t → M y u → (Links K x u ↔ Links K z t)
```

## SymmetryProduct

`NativeTotalProduct` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → X → Prop
fun {X} K e o x y z => Radial (Links K) e y ∧ (x = o ∧ z = o ∨ ∃ M N, LinkedPair K M N ∧ M e x ∧ M
  y z)
```

## Trial

`NativeTotalBasis` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → Prop
fun {X} K e f o => ConstantRow K o e ∧ Origin (Links K) o ∧ AxisOrbit K e o ∧ Orient K e ∧
  StableSwap K e f
```

## Turn

`NativeStateSymmetryInversion` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧ (∀ (x y z : X), D x y → D y z → SameRow
  Q x z) ∧ ¬∀ (x y : X), D x y → SameRow Q x y
```

## Variation

`NativeSightResponse` · definition

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
fun {X} K e f x y => Role K x y ∨ Same (Links K) e x y ∧ Same (Links K) f x y
```

## Transport

`NativePencilOrbitData` · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop
fun {X} K S => (∀ (x : X), ∃ u, S x u) ∧ (∀ (u : X), ∃ x, S x u) ∧ KeepsLabels K S
```

## Equivalent

`NativeSeedCubeEquivalent` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q R => ∀ (x y : X), Q x y ↔ R x y
```

## Populated

`NativeSeedFixed` · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
fun {X} K => ∃ x y z, K x y z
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
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q : X → X → Prop} {k : X} {M : X → X → Prop}, Parallel Q M → (∀ {x y : X}, M x y →
  Same Q k x y) → Slide Q k M
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil` · inductive in `NativeTranslationCancel`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.mk` · constructor in `NativeTranslationCancel`

```lean
∀ {X : Type} {Q : X → X → Prop} {f : X} {D : X → X → Prop}, RespectsPencils Q D → (∀ {x y : X}, D
  x y → Same Q f x y) → AlongPencil Q f D
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils` · inductive in `NativeTranslationTest`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils.mk` · constructor in `NativeTranslationTest`

```lean
∀ {X : Type} {Q D : X → X → Prop}, (∀ (x : X), ∃ y, D x y) → (∀ {k x y u v : X}, ¬Origin Q k →
  Same Q k x y → D x u → D y v → Same Q k u v) → RespectsPencils Q D
```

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
