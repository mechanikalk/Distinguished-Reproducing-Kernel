# Local tests and their dependencies

The [formal input](ReturnCoDatum.lean) is expanded separately in the [premise audit](coherence-premises.md). This file expands all local definitions including auxiliary predicates used during reconstruction. The [audit](coherence-audit.json) records the complete dependency signatures.

## co_datum

`ReturnCoDatum` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D M, co_test Q e o D M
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

## Chain

`NativeStateSymmetryGroup` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} D M x z => ∃ y, D x y ∧ M y z
```

## co_overlap

`ReturnCoTest` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D H => ∃ x y z k, Chain (Chain D H) (Chain D H) x y ∧ Chain (Chain D D) (Chain H H) x z
  ∧ Q y k ∧ Q z k
```

## co_process

`ReturnCoTest` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ er_fresh Q e M ∧ (∀ (x : X),
  ∃ t, Radial Q e t ∧ Radial Q x t) ∧ co_turns Q e o ∧ ∀ (D : X → X → Prop), sc_pair Q D D →
  co_trials Q e o D
```

## co_single

`ReturnCoSingle` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
  S a ∧ Q a k ∧ ∀ (z : X), S z → Q z k → z = a
```

## co_stage

`ReturnCoDirection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧ (∀ (x : X),
  ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

## co_target

`ReturnCoTarget` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e o a => a = o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧ S a ∧ Q a k ∧ ∀ (z : X),
  S z → Q z k → z = a
```

## co_test

`ReturnCoDatum` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e o D M => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ co_process (ProbeHit Q D) e o
  M
```

## co_trials

`ReturnCoTest` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o D => ∀ (a : X), Radial Q e a → a = o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a
  ∧ S a ∧ Q a k ∧ (∀ (z : X), S z → Q z k → z = a) ∧ co_overlap Q D H
```

## co_turns

`ReturnCoTest` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x : X), ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ ∃ f D, sx_quiet Q e f
  ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D
```

## er_fresh

`ReturnEdgeGrowth` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q e M => ∀ (x : X), Radial Q e x → ∃ y k, (∀ (P : X → Prop), P x → (∀ (u v : X), P u → M u
  v → P v) → P y) ∧ Q y k ∧ ¬Q x k
```

## ex_shift

`ReturnExcProjection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## ge_walk

`ReturnGeoWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e M S a => ∀ (P : (X → Prop) → X → Prop), (∀ (x : X), M e x → P (sx_quiet Q e) x) → (∀
  (A : X → Prop) (x y : X), P A x → M x y → P (sx_next Q A) y) → P S a
```

## pj_axis

`ReturnProjectivityFrame` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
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

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge` · inductive in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk` · constructor in `NativeProfileBridge`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```

* `Eq` · inductive in `Init.Prelude`
* `Eq.refl` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `False` · inductive in `Init.Prelude`
* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Not` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
