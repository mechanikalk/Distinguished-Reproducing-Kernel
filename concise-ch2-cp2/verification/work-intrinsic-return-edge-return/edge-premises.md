# Which propositions follow from the datum?

The single predicate `er_datum Q` is an existence statement about reference marks and motions of a binary relation. Its mathematical conditions are expanded below. It is equivalent to the earlier `pj_datum Q`. The proof of equivalence uses the earlier development. The input definition uses none of its conclusions.

## Entry point

[Source](ReturnEdgeDatum.lean)

```lean
∀ {X : Type} {Q : X → X → Prop}, er_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

## Dependency scopes

The counts are transitive and overlap. The first two rows expand definitions. The remaining rows include proofs. The three closed examples are outside the abstract scope.

| Scope | Declarations |
|---|---:|
| Formal input | 34 |
| Pointwise contact and eventual gain | 25 |
| Reconstructing the two-step diagrams | 207 |
| Origin and angular return | 211 |
| Reconstruction and row transfer | 6421 |
| Growth and stationary points | 6447 |
| Equivalence, recovered tables and marks | 6890 |
| All abstract results | 6954 |

## Reconstruction

### er_axis_of

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, er_answers Q e o → pj_axis Q e o
```

### er_seed_origin

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, er_seed Q e o → Origin Q o
```

### er_one_time

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X}, er_stage Q e o → ∀ {S : X → Prop}, sx_layer Q e S → S
  e → Q e k → (∀ (z : X), S z → Q z k → z = e) → ∀ (z : X), sx_next Q (sx_quiet Q e) z → Aligned Q
  e z
```

### er_normalize

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X}, lm_base Q e o → er_guard Q e → Radial Q e a →
  er_contact Q e a b → er_match Q e a b
```

### er_diagram

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X}, lm_base Q e o → er_guard Q e → Radial Q e a →
  Radial Q e b → er_match Q e a b → ∃ H J A B t w v, sc_pair Q H J ∧ sc_pair Q A B ∧ A e b ∧ A a v
  ∧ H e t ∧ H t a ∧ H b w ∧ H w v
```

### er_law

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, lm_base Q e o → er_answers Q e o → lm_law Q e o
```


## Motion and actual expansion

### er_dichotomy

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_seed Q e o → ex_shift Q e o M →
  (∃ x, Radial Q e x ∧ M x x) ∨ gr_return Q e o M
```

### er_progress

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_process Q e o M ↔ er_flow Q e o M
```

### er_same_motion

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_process Q e o M ↔ gr_return Q e o
  M
```

### er_window

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, gr_return Q e o M → ∀ (x : X) (n :
  Nat), ∃ i t, (i = n + 1 ∨ i = n + 2) ∧ Radial Q e t ∧ ∀ (j : Nat) (z : X), gr_path M x j z → (Q
  z t ↔ j = i)
```

### er_growth

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_flow Q e o M → ∀ (x : X) (n :
  Nat), have S := gr_past Q M x n; have T := gr_past Q M x (n + 1); (∀ (u : X), S u → T u) ∧ (∀ (K
  : X → X → X → Prop) (u v w : X), S u → S v → S w → (Seen K T u v w ↔ Seen K S u v w)) ∧ (∃ y, T
  y ∧ ¬S y ∧ ∀ (z : X), T z ∧ ¬S z ↔ SameRow Q y z) ∧ ∃ i y t, (i = n + 1 ∨ i = n + 2) ∧ gr_path M
  x i y ∧ Radial Q e t ∧ Q y t ∧ (∀ (z : X), S z → ¬Q z t) ∧ ∀ (j : Nat) (z : X), gr_path M x j z
  → (Q z t ↔ j = i)
```


## Return and its reconstruction rules

### er_joint

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_process Q e o M → Origin Q o ∧
  tr_step Q e o M ∧ pj_axis Q e o ∧ lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e ∧ er_guard Q e ∧
  er_trials Q e o ∧ (∀ (z : X), sx_next Q (sx_quiet Q e) z ↔ Aligned Q e z) ∧ (sc_read Q e o fun H
  => Chain H H) ∧ lm_echo Q e (Dual Q e true)
```

### er_projective

```lean
∀ {X : Type} {Q : X → X → Prop}, er_datum Q ↔ pj_datum Q
```

### er_equation

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L ↔ (∃ o D M, er_test Q e o D M) ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### er_unique

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {D M N R' : X → X → Prop}, er_test Q e o D M →
  er_test Q a b N R' → o = b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧ ∀ (x y z : X), D x y → N x z →
  SameRow Q y z
```

### er_record

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L → ∀ (n m : Nat), fold_record K n (fold_record L m ((∃ o D M, er_test Q e o D M ∧
  Equivalent (ProbeHit Q D) (Links K) ∧ tr_step (ProbeHit Q D) e o M ∧ (sc_read (ProbeHit Q D) e o
  fun H => Chain H H) ∧ ∀ (x : X) (i : Nat), ∃ j y t, (j = i + 1 ∨ j = i + 2) ∧ gr_path M x j y ∧
  Radial (ProbeHit Q D) e t ∧ ProbeHit Q D y t ∧ ∀ (z : X), gr_past (ProbeHit Q D) M x i z →
  ¬ProbeHit Q D z t) ∧ (∃ a D M, er_test (Links K) e a D M) ∧ (∃ b D M, er_test (Links L) e b D M)
  ∧ Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧ (∀ (Y : Type) (R : Y → Y → Prop),
  er_datum R ↔ pj_datum R) ∧ (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
  rf_solution R E A B ↔ (∃ O D M, er_test R E O D M) ∧ Agree A (Dual R E true) ∧ Agree B (Dual R E
  false)) ∧ ∀ (j : Nat) (P : Prop), (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))
```


## Counterexamples and limits

### er_freeze

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, er_flow Q e o M → ∃ a N, Radial Q e
  a ∧ a ≠ e ∧ ex_shift Q a o N ∧ (∀ (x : X), ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q a y) ∧
  er_answers Q a o ∧ (∀ (n : Nat), ∃ z, gr_past Q N o (n + 1) z ∧ ¬gr_past Q N o n z) ∧ (∃ x,
  Radial Q a x ∧ N x x ∧ ∀ (n : Nat) (y : X), gr_path N x n y → SameRow Q x y) ∧ ¬er_fresh Q a N ∧
  ¬∃ i T, er_flow Q a i T
```

### er_no_match

```lean
∃ X K e f o M, (∀ (x y : X), Links K x y → Links K y x) ∧ ex_shift (Links K) e o M ∧ (∀ (x : X), ∃
  y D, sc_turn (Links K) D ∧ D o o ∧ D x y ∧ Aligned (Links K) e y) ∧ er_fresh (Links K) e M ∧
  Expands K K ∧ (∀ (u : X), dg_uniform K u ↔ u = e) ∧ (∀ (x : X), ∃ w, Response K e f x 3 2 w) ∧
  ¬er_answers (Links K) e o
```

### er_examples

```lean
∃ X Y K C e f d E F b, er_datum (Links K) ∧ er_datum (Links C) ∧ rf_solution (Links K) e K
  (cs_face_other K) ∧ rf_solution (Links C) E C (cs_face_other C) ∧ Plus (Links K) e f e e d ∧
  Plus (Links C) E F E E b ∧ ¬bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C)
  (cs_face_other C) b
```

### er_missing

```lean
∃ X Q e f o i, er_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧ hr_unbounded Q e
  f ∧ ¬(hr_hit Q e o ∧ sd_fixed Q e f o)
```

## Definitions reached from the formal input

Each definition below is reached by unfolding the input alone. Short names are for readability. Full names and their exact owners appear in the [audit](edge-audit.json).

### er_datum

`ReturnEdgeDatum`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D M, er_test Q e o D M
```

### Aligned

`NativePencilOrbitBase`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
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

### er_answers

`ReturnEdgeContact`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a b : X), Radial Q e a → Radial Q e b → a = o ∨ b = o ∨ er_contact Q e a b
```

### er_contact

`ReturnEdgeContact`

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} Q e a b => ∃ M N A B S k j u v, sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧ rb_walk Q e b M S
  u v ∧ S u ∧ Q u k ∧ (∀ (z : X), S z → Q z k → z = a) ∧ B k j ∧ Q v j
```

### er_fresh

`ReturnEdgeGrowth`

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q e M => ∀ (x : X), Radial Q e x → ∃ y k, (∀ (P : X → Prop), P x → (∀ (u v : X), P u → M u
  v → P v) → P y) ∧ Q y k ∧ ¬Q x k
```

### er_process

`ReturnEdgeDatum`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ (∀ (x : X), ∃ y D, sc_turn Q
  D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o ∧ er_fresh Q e M
```

### er_test

`ReturnEdgeDatum`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e o D M => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ er_process (ProbeHit Q D) e o
  M
```

### ex_shift

`ReturnExcProjection`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### rb_walk

`ReturnBasisWalk`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → Prop) → X → X → Prop
fun {X} Q e b M S a z => ∀ (P : (X → Prop) → X → X → Prop), (∀ (x y : X), M e x → M b y → P
  (sx_quiet Q e) x y) → (∀ (A : X → Prop) (x y u v : X), P A x y → M x u → M y v → P (sx_next Q A)
  u v) → P S a z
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

### sx_next

`SymmetryTrackLayer`

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q S z => ∃ y, ¬Origin Q y ∧ S y ∧ sx_quiet Q y z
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
