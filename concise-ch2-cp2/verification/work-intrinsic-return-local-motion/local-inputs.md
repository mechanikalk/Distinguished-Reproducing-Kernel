# Local tests and their dependencies

The [formal input](ReturnLocalDatum.lean) is expanded separately in the [premise audit](local-premises.md). This file expands all local definitions including the derived column test. The [audit](local-audit.json) records the complete dependency signatures.

## lm_datum

`ReturnLocalDatum` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D, lm_test Q e o D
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

## Covers

`NativeStateSymmetryRelation` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} D => (∀ (x : X), ∃ y, D x y) ∧ ∀ (y : X), ∃ x, D x y
```

## dr_invariant

`ReturnDirectionEigen` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, ¬Origin Q x ∧ M x y ∧ Aligned Q x y
```

## lm_anchored

`ReturnLocalCarryOrigin` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ (∃ M, tr_step Q e o M) ∧ (∀ (x : X), ∃ y D,
  sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

## lm_base

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, tr_step Q e o M) ∧ (∀ (x : X),
  ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

## lm_bound

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ (M N : X → X → Prop), lm_pair Q M N → pj_fixes Q M e → lm_moves Q M → ∀ (x y :
  X), pj_fixes Q M x → pj_fixes Q M y → ¬Aligned Q e x → ¬Aligned Q e y → Aligned Q x y
```

## lm_echo

`ReturnLocalColumn` · definition

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → Prop
fun {X} Q e K => ∀ (x z : X), K x e z → ∃ y u v, K y e u ∧ K e y v ∧ ∀ (A B : X → X → Prop),
  sc_pair Q A B → (ProbeHit Q A z e ↔ ProbeHit Q A u v)
```

## lm_law

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => lm_base Q e o ∧ lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e
```

## lm_mobile

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ (M N : X → X → Prop), lm_pair Q M N → ¬pj_fixes Q M e → dr_invariant Q M
```

## lm_moves

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, M x y ∧ ¬Aligned Q x y
```

## lm_pair

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => Covers M ∧ Covers N ∧ ∀ {x y u v : X}, M x u → N y v → ∀ (A B : X → X → Prop),
  sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)
```

## lm_support

`ReturnLocalBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ M N, lm_pair Q M N ∧ pj_fixes Q M e ∧ lm_moves Q M ∧ ∀ (x : X), sx_quiet Q e x →
  pj_fixes Q M x
```

## lm_test

`ReturnLocalDatum` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o D => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ lm_anchored (ProbeHit Q D) e o ∧
  lm_support (ProbeHit Q D) e ∧ lm_bound (ProbeHit Q D) e ∧ lm_mobile (ProbeHit Q D) e
```

## pj_axis

`ReturnProjectivityFrame` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
```

## pj_fixes

`ReturnProjectivityBase` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → Prop
fun {X} Q M x => ∃ u, M x u ∧ Aligned Q x u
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

## sx_quiet

`SymmetryTrackHidden` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

## tr_step

`ReturnTransBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ (∃ f u v, sx_quiet Q e f ∧ M u v ∧ Q u f ∧ Q v f) ∧ ∀ (x
  y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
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
