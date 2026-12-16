# Local tests and their dependencies

The [formal input](ReturnEdgeDatum.lean) is expanded separately in the [premise audit](edge-premises.md). This file expands all local definitions including auxiliary predicates used during reconstruction. The [audit](edge-audit.json) records the complete dependency signatures.

## er_datum

`ReturnEdgeDatum` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D M, er_test Q e o D M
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

## er_answers

`ReturnEdgeContact` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a b : X), Radial Q e a → Radial Q e b → a = o ∨ b = o ∨ er_contact Q e a b
```

## er_cell

`ReturnEdgeWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a k => ∃ F W M N I, er_walk Q F W ∧ sc_pair Q M N ∧ I e ∧ (∀ (z : X), F I z → I z) ∧
  (∀ (z : X), I z → Q z k → z = a) ∧ ∀ (A B : X → X → Prop), sc_pair Q A B → ∃ t v j, A e t ∧ W M
  t v ∧ B k j ∧ Q v j ∧ F (Eq e) v
```

## er_contact

`ReturnEdgeContact` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a b => ∃ M N A B S k j u v, sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧ rb_walk Q e b M S
  u v ∧ S u ∧ Q u k ∧ (∀ (z : X), S z → Q z k → z = a) ∧ B k j ∧ Q v j
```

## er_flow

`ReturnEdgeFlow` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ (∀ (x : X), ∃ y D, sc_turn Q
  D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o ∧ ∀ (x : X), Radial Q e x → ¬M x x
```

## er_fresh

`ReturnEdgeGrowth` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q e M => ∀ (x : X), Radial Q e x → ∃ y k, (∀ (P : X → Prop), P x → (∀ (u v : X), P u → M u
  v → P v) → P y) ∧ Q y k ∧ ¬Q x k
```

## er_guard

`ReturnEdgePairs` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ (k : X), Q e k → ∃ F W, er_walk Q F W ∧ er_keep Q e e k F
```

## er_keep

`ReturnEdgePairs` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → ((X → Prop) → X → Prop) → Prop
fun {X} Q e a k F => ∃ I, I e ∧ (∀ (z : X), F I z → I z) ∧ ∀ (z : X), I z → Q z k → z = a
```

## er_match

`ReturnEdgePairs` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a b => ∃ F W M N A B k j u v, er_walk Q F W ∧ sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧
  er_keep Q e a k F ∧ W M e u ∧ F (Eq e) u ∧ Q u k ∧ W M b v ∧ B k j ∧ Q v j
```

## er_pairs

`ReturnEdgePairs` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a b : X), Radial Q e a → Radial Q e b → a = o ∨ b = o ∨ er_match Q e a b
```

## er_process

`ReturnEdgeDatum` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ (∀ (x : X), ∃ y D, sc_turn Q
  D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o ∧ er_fresh Q e M
```

## er_seed

`ReturnEdgeOrigin` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ (∃ M, ex_shift Q e o M ∧ ¬M e e) ∧ (∀ (x : X), ∃ y
  D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o
```

## er_stage

`ReturnEdgeStage` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧ (∀ (x : X),
  ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

## er_test

`ReturnEdgeDatum` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e o D M => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ er_process (ProbeHit Q D) e o
  M
```

## er_trials

`ReturnEdgeWalk` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ k, Q a k) ∧ ∀ (k : X), Q a k → er_cell Q e a
  k
```

## er_walk

`ReturnEdgeWalk` · definition

```lean
{X : Type} → (X → X → Prop) → ((X → Prop) → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop
fun {X} Q F W => ∀ (P : ((X → Prop) → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop), (P
  (sx_next Q) fun M => M) → (∀ (H : (X → Prop) → X → Prop) (V : (X → X → Prop) → X → X → Prop), P
  H V → P (fun S => sx_next Q (H S)) fun M => Chain (V M) M) → P F W
```

## ex_shift

`ReturnExcProjection` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## pj_axis

`ReturnProjectivityFrame` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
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

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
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
