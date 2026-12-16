# Which propositions follow from the datum?

The single predicate `lm_datum Q` is an existence statement about reference marks and motions of a binary relation. Its mathematical conditions are expanded below. It is equivalent to the earlier `pj_datum Q`. The proof of equivalence uses the earlier development. The input definition uses none of its conclusions.

## Entry point

[Source](ReturnLocalRecord.lean)

```lean
∀ {X : Type} {Q : X → X → Prop}, lm_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

## Dependency scopes

The counts are transitive and overlap. The first two rows expand definitions. The remaining rows include proofs. The three closed examples are outside the abstract scope.

| Scope | Declarations |
|---|---:|
| Formal input | 38 |
| Reference motion tests | 29 |
| Incidence and commutativity | 714 |
| Origin and sign | 6373 |
| Reconstruction and row transfer | 6301 |
| Reference column and finite extension | 6429 |
| Equivalence, recovered tables and marks | 6765 |
| All abstract results | 6795 |

## Reconstruction

### lm_prechart

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, lm_base Q e o → lm_support Q e → lm_bound Q e → ∃ Y R G
  E F O, Bridge Q R G ∧ (∀ (u v : Y), SameRow R u v → u = v) ∧ G e E ∧ G o O ∧ Start R E F O
```

### lm_anchor_iff

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, lm_anchored Q e o ↔ lm_base Q e o
```

### lm_iv

```lean
∀ {X : Type} {Q : X → X → Prop} {x y z : X} {D : X → X → Prop}, (∀ (x y : X), Q x y → Q y x) →
  sc_pair Q D D → (∀ (x y : X), ProbeHit Q D x y → ProbeHit Q D y x) → D x y → D y z → SameRow Q z
  x
```

### lm_sign

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop}, (∀ (x y : X), Q x y → Q y x) →
  sc_pair Q D D → lm_law (ProbeHit Q D) e o → (∀ {x y : X}, D x y → SameRow Q x y) ∨ ∀ {x y : X},
  D x y → po_neg (ProbeHit Q D) o x y
```

### lm_pivot_commutative

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Spine Q e f o → (∀ (A B : X → X → Prop), lm_pair Q A
  B ↔ pj_pair Q A B) → lm_bound Q e → Abelian Q e f
```

### lm_exact

```lean
∀ {X : Type} {Q : X → X → Prop}, lm_datum Q ↔ pj_datum Q
```


## What returns

### lm_selection

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L ↔ (∃ o D, lm_test Q e o D) ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### lm_at_unit

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X}, (∃ o D, lm_test Q e o D) ↔ ∃ K, rf_solution Q e K
  (cs_face_other K) ∧ (∀ (U : X → X → X → Prop), cs_object K U ↔ cs_object (cs_face_other K) U) ∧
  (∃ a M, lm_test (Links K) e a M) ∧ ∃ b N, lm_test (Links (cs_face_other K)) e b N
```

### lm_same_marks

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {D M : X → X → Prop}, lm_test Q e o D → lm_test Q a
  b M → o = b ∧ (∃ N, Bridge Q Q N ∧ N e a) ∧ ∀ (x y z : X), D x y → M x z → SameRow Q y z
```

### lm_output

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e o a : X} {D : X → X → Prop} {L : X → X →
  X → Prop}, lm_test Q e o D → rf_solution Q a K L → Equivalent (ProbeHit Q D) (Links K) ∧ (∀ (x :
  X), Origin Q x ↔ x = o) ∧ (∀ (x y : X), (∃ z, K x y z) ∧ ∃ z, L x y z) ∧ Agree (ReadQ L) (ReadQ
  K) ∧ Agree (ReadS L) (ReadS K)
```

### lm_record

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L → ∀ (n m : Nat), fold_record K n (fold_record L m ((∃ o D, lm_test Q e o D ∧ Equivalent
  (ProbeHit Q D) (Links K) ∧ lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true)) ∧ (∃ a M,
  lm_test (Links K) e a M) ∧ (∃ b N, lm_test (Links L) e b N) ∧ Agree (ReadQ L) (ReadQ K) ∧ Agree
  (ReadS L) (ReadS K) ∧ (∀ (Y : Type) (R : Y → Y → Prop), lm_datum R ↔ pj_datum R) ∧ (∀ (Y : Type)
  (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop), rf_solution R E A B ↔ (∃ O D, lm_test R E O
  D) ∧ Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧ ∀ (j : Nat) (P : Prop), (fold_record
  K j P ↔ P) ∧ (fold_record L j P ↔ P)))
```


## The last motion test

### lm_feedback

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, lm_base Q e o → lm_support Q e → lm_bound Q e →
  (lm_mobile Q e ↔ lm_echo Q e (Dual Q e true))
```

### lm_storage

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, lm_base Q e o → lm_support Q e → lm_bound Q e → ∃ Y R G
  E F O, Bridge Q R G ∧ (∀ (u v : Y), SameRow R u v → u = v) ∧ G e E ∧ G o O ∧ Start R E F O ∧
  (lm_mobile Q e ↔ ∀ (S : Y → Prop), Batch S → (∃ x, S x) → ∃ T, cl_larger (ev_kernel R E) S T)
```

### lm_return_iff

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop}, lm_test Q e o D ↔ (∀ (x y : X), Q x
  y → Q y x) ∧ sc_pair Q D D ∧ lm_anchored (ProbeHit Q D) e o ∧ lm_support (ProbeHit Q D) e ∧
  lm_bound (ProbeHit Q D) e ∧ lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true)
```


## Closed examples and limits

### lm_no_echo

```lean
∃ X K e f o, lm_anchored (Links K) e o ∧ lm_support (Links K) e ∧ lm_bound (Links K) e ∧ Expands K
  K ∧ (∀ (u : X), dg_uniform K u ↔ u = e) ∧ (∀ (x : X), ∃ w, Response K e f x 3 2 w) ∧ ¬lm_mobile
  (Links K) e ∧ ¬lm_echo (Links K) e (Dual (Links K) e true)
```

### lm_examples

```lean
∃ X Y K C e f d E F b, lm_datum (Links K) ∧ lm_datum (Links C) ∧ rf_solution (Links K) e K
  (cs_face_other K) ∧ rf_solution (Links C) E C (cs_face_other C) ∧ Plus (Links K) e f e e d ∧
  Plus (Links C) E F E E b ∧ ¬bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C)
  (cs_face_other C) b
```

### lm_missing

```lean
∃ X Q e f o i, lm_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧ hr_unbounded Q e
  f ∧ ¬(hr_hit Q e o ∧ sd_fixed Q e f o)
```

## Definitions reached from the formal input

Each definition below is reached by unfolding the input alone. Short names are for readability. Full names and their exact owners appear in the [audit](local-audit.json).

### lm_datum

`ReturnLocalDatum`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D, lm_test Q e o D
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

### SameRow

`NativePolarNames`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

### dr_invariant

`ReturnDirectionEigen`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, ¬Origin Q x ∧ M x y ∧ Aligned Q x y
```

### lm_anchored

`ReturnLocalCarryOrigin`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x y : X), Q x y → Q y x) ∧ (∃ M, tr_step Q e o M) ∧ (∀ (x : X), ∃ y D,
  sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

### lm_bound

`ReturnLocalBase`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ (M N : X → X → Prop), lm_pair Q M N → pj_fixes Q M e → lm_moves Q M → ∀ (x y :
  X), pj_fixes Q M x → pj_fixes Q M y → ¬Aligned Q e x → ¬Aligned Q e y → Aligned Q x y
```

### lm_mobile

`ReturnLocalBase`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∀ (M N : X → X → Prop), lm_pair Q M N → ¬pj_fixes Q M e → dr_invariant Q M
```

### lm_moves

`ReturnLocalBase`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M => ∃ x y, M x y ∧ ¬Aligned Q x y
```

### lm_pair

`ReturnLocalBase`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => Covers M ∧ Covers N ∧ ∀ {x y u v : X}, M x u → N y v → ∀ (A B : X → X → Prop),
  sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)
```

### lm_support

`ReturnLocalBase`

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ M N, lm_pair Q M N ∧ pj_fixes Q M e ∧ lm_moves Q M ∧ ∀ (x : X), sx_quiet Q e x →
  pj_fixes Q M x
```

### lm_test

`ReturnLocalDatum`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o D => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ lm_anchored (ProbeHit Q D) e o ∧
  lm_support (ProbeHit Q D) e ∧ lm_bound (ProbeHit Q D) e ∧ lm_mobile (ProbeHit Q D) e
```

### pj_axis

`ReturnProjectivityFrame`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a : X), Radial Q e a → a = o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ (b : X),
  SameRow Q a b → b = a
```

### pj_fixes

`ReturnProjectivityBase`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → Prop
fun {X} Q M x => ∃ u, M x u ∧ Aligned Q x u
```

### sc_pair

`SymmetryCorePair`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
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

### tr_step

`ReturnTransBase`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ (∃ f u v, sx_quiet Q e f ∧ M u v ∧ Q u f ∧ Q v f) ∧ ∀ (x
  y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## Structures and remaining primitives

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
