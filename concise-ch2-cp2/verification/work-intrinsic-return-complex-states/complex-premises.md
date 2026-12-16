# What the formal datum supplies

The kernel signature below is the entry point. The only hypothesis after the type and relation parameters is `pj_datum Q`. Some implications and equivalences inside the conclusion describe precisely what further tests would suffice. A test described in that way has not been proved to hold for every input.

## Main theorem

[Source](ReturnComplexDatum.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop}, pj_datum Q → ∃ e K, rf_solution Q e K (cs_face_other K) ∧ (∀ (U :
  X → X → X → Prop), cs_object K U ↔ cs_object (cs_face_other K) U) ∧ (∀ (x y : X), UnitInterior
  (Links K) x → UnitInterior (Links K) y → ∃ b, cs_face_neg (Links K) y b ∧ UnitInterior (Links K)
  b ∧ ∀ (z : X), cs_face_other K x y z ↔ ∃ a, K x b a ∧ inverse (Links K) e a z) ∧ ∃ Y R E F O I,
  cx_frame K e R E F O ∧ AxialPhase R E F O I ∧ (∀ (x : Y), ∃ α β, cs_grid R E F I x α β) ∧ ((∀ (α
  : (Y → Prop) × (Y → Prop)), cs_state R E F α → cs_eq (cs_add R E F α (cs_neg R E F O α))
  (cs_zero R E F O)) ↔ ∀ (U : Y → Prop), mc_state R E F U → ¬sd_eq (mc_sum R E F U (mc_point R E F
  E)) U) ∧ ((∀ (α β : (Y → Prop) × (Y → Prop)), cs_state R E F α → cs_state R E F β → ∃ x, cs_grid
  R E F I x α β) ↔ hr_hit R E O ∧ sd_fixed R E F O)
```

## Dependency scopes

Each count is for its own transitive closure. These sets overlap. The first row expands the input definition. The others include proof terms.

| Scope | Declarations |
|---|---:|
| Formal input | 52 |
| Main theorem | 7290 |
| Changing face on the original labels | 7070 |
| Scalar identities and inverse criterion | 1296 |
| Completed plane and both readings | 1350 |
| Coordinates and representation tests | 7500 |
| All abstract roots | 7631 |

## Completion conditions

The following tests identify where a condition enters. All three signatures are taken from the checked environment.

### cs_neg_test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, rf_law Q e o → Start Q e f o → ((∀ (α : (X → Prop) ×
  (X → Prop)), cs_state Q e f α → cs_eq (cs_add Q e f α (cs_neg Q e f o α)) (cs_zero Q e f o)) ↔
  hr_unbounded Q e f)
```

### cs_frame_onto

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {E F O I : Y}, rf_solution Q e K L → cx_frame K e R E F O → AxialPhase R E F
  O I → ((∀ (α β : (Y → Prop) × (Y → Prop)), cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R
  E F I x α β) ↔ rv_closed K)
```

### cs_missing

```lean
∃ X Q e f o i, pj_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧ hr_unbounded Q e
  f ∧ ¬(hr_hit Q e o ∧ sd_fixed Q e f o)
```

## Definitions reached from the formal input

Each definition below is reached by unfolding the input alone. Short names are for readability. Full names and their exact owners appear in the [audit](complex-audit.json).

### pj_datum

`ReturnProjectivityFixed`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e, DistinctAxis Q e ∧ ∃ Y R G E O, (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E
  ∧ pj_law R E O
```

### Aligned

`NativePencilOrbitBase`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

### Covers

`NativeStateSymmetryRelation`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} D => (∀ (x : X), ∃ y, D x y) ∧ ∀ (y : X), ∃ x, D x y
```

### DistinctAxis

`NativeStateSymmetryAcross`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ {x y : X}, Radial Q e x → SameRow Q y x → y = x
```

### IntrinsicSum

`NativeFrameTranslateProbe`

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

### LineMotion

`NativeTotalPairs`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

### Origin

`NativeRadial`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} P x => ∀ (y : X), ¬P x y
```

### ProbeHit

`NativeGenerationProbesCore`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
```

### Radial

`NativeRadial`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

### Same

`NativeIncidenceGrid`

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

### SameProbes

`NativeGenerationProbesCore`

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q x y u v => ∀ (D : X → X → Prop), Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)
```

### SameRow

`NativePolarNames`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

### Thin

`NativeDirectionPanel`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ {x y : X}, SameRow Q x y → ¬x ≠ y
```

### dr_invariant

`ReturnDirectionEigen`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, ¬Origin Q x ∧ M x y ∧ Aligned Q x y
```

### pj_axis

`ReturnProjectivityFrame`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
```

### pj_base

`ReturnProjectivityReconstruct`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => sc_base Q e o ∧ pj_axis Q e o ∧ pj_support Q e
```

### pj_bound

`ReturnProjectivityBound`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (M N : X → X → Prop), pj_pair Q M N → ∀ (x y : X), ¬Origin Q x → ¬Origin Q y →
  ¬Aligned Q x y → pj_fixes Q M x → pj_fixes Q M y → ∀ (z : X), pj_fixes Q M z → Aligned Q x z ∨
  Aligned Q y z ∨ ∀ (w : X), pj_fixes Q M w
```

### pj_fixes

`ReturnProjectivityBase`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → Prop
fun {X} Q M x => ∃ u, M x u ∧ Aligned Q x u
```

### pj_law

`ReturnProjectivityLaw`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => pj_base Q e o ∧ pj_bound Q ∧ pj_one Q
```

### pj_one

`ReturnProjectivityBase`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∀ (M N : X → X → Prop), pj_pair Q M N → dr_invariant Q M
```

### pj_pair

`ReturnProjectivityBase`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => Covers M ∧ Covers N ∧ ∀ {x y u v : X}, M x u → N y v → SameProbes Q x y u v
```

### pj_support

`ReturnProjectivityFrame`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧ (∀ (x : X), sx_quiet Q e x → pj_fixes Q M
  x) ∧ ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬Aligned Q b u
```

### po_flip

`ReturnPolarityBase`

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => ∃ z, po_neg Q o y z ∧ Q x z
```

### po_neg

`ReturnPolarityBase`

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q o x y => IntrinsicSum Q x y o
```

### po_other

`ReturnPolarityCore`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ o, Origin Q o ∧ po_flip Q o x y
```

### sc_base

`SymmetryCoreBase`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧ (∀ (x : X),
  ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ ∀ (x : X), (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet
  Q e x
```

### sc_pair

`SymmetryCorePair`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
```

### sc_shift

`SymmetryCoreShift`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ M a, Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧ ∀ (x : X), ∃ T y, Parallel Q T ∧ T
  o x ∧ T e y ∧ M x y
```

### sc_turn

`SymmetryCorePair`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D => (∀ (x : X), ∃ y, D x y) ∧ (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v
  → ∀ (M N : X → X → Prop), sc_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)
```

### sx_quiet

`SymmetryTrackHidden`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

## Structures and remaining primitives

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge` · inductive in `NativeProfileBridge`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk` · constructor in `NativeProfileBridge`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y) →
  (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R
  G
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation` · inductive in `NativeFrameDilation`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk` · constructor in `NativeFrameDilation`

```lean
∀ {X : Type} {Q T : X → X → Prop}, (∀ (x : X), ∃ y, T x y) → (∀ {x y : X}, T x y → Radial Q x y) →
  (∀ {k x y u v : X}, ¬Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v) → Dilation Q T
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel` · inductive in `NativeGenerationShiftCore`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk` · constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y u
  v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Parallel Q M
```

* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum` · inductive in `NativeFrameTranslateProbe`
* `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk` · constructor in `NativeFrameTranslateProbe`

```lean
∀ {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}, (∀ (x y : X), ∃ z, T x y z) → (∀ {o : X},
  Origin Q o → ∀ (x : X), T o x x ∧ T x o x) → (∀ {k x u y v z w : X}, ¬Origin Q k → Same Q k x u
  → Same Q k y v → T x y z → T u v w → Same Q k z w) → ProbeSum Q T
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
