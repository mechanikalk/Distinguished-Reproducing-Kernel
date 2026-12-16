# Which propositions follow from the datum?

The single predicate `co_datum Q` is an existence statement about reference marks and motions of a binary relation. Its mathematical conditions are expanded below. It is equivalent to the earlier `pj_datum Q`. The proof of equivalence uses the earlier development. The input definition uses none of its conclusions.

## Entry point

[Source](ReturnCoDatum.lean)

```lean
∀ {X : Type} {Q : X → X → Prop}, co_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

## Dependency scopes

The counts are transitive and overlap. The first two rows expand definitions. The remaining rows include proofs. The four closed examples are outside the abstract scope.

| Scope | Declarations |
|---|---:|
| Formal input | 37 |
| One-target and product tests | 26 |
| Extending the product observation to every column | 157 |
| Origin and angular return | 293 |
| Reconstruction and scalar commutation | 6365 |
| Square roots, negative unit and thermal responses | 6570 |
| Equivalence, recovered tables and marks | 6954 |
| All abstract results | 7082 |

## Reference and origin

### co_common

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, pj_axis Q e o → (∀ (x : X), ∃ t, Radial Q e t ∧ Radial
  Q x t) → ∀ (x : X), Aligned Q x o
```

### co_fixed

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D H : X → X → Prop}, (∀ (x y : X), Q x y → Q y x) →
  co_trials Q e o H → e ≠ o → (∀ (x : X), ∃ t, Radial Q e t ∧ Radial Q x t) → Bridge Q Q D → ∀ (z
  : X), D o z → z = o
```

### co_origin

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M₀ : X → X → Prop}, co_process Q e o M₀ → Origin Q o
```

### co_one_time

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X}, co_stage Q e o → ∀ {S : X → Prop}, sx_layer Q e S → S
  e → Q e k → (∀ (z : X), S z → Q z k → z = e) → ∀ (z : X), sx_next Q (sx_quiet Q e) z → Aligned Q
  e z
```

### co_initial

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G → ct_axis Q e o
```

### co_step

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G → tr_step Q e o G
```


## Composition and exact agreement

### co_product_iff

```lean
∀ {X : Type} {Q D H J : X → X → Prop}, Bridge Q Q D → sc_pair Q H J → (co_overlap Q D H ↔ rs_edge
  Q H J D)
```

### co_natural

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M N : X → X → Prop}, (∀ (x y : X), Q x y → Q y x) →
  Origin Q o → ¬Origin Q e → pj_axis Q e o → (¬∀ (y : X), Aligned Q e y) → (∀ (x : X), ∃ y D,
  Bridge Q Q D ∧ D x y ∧ Aligned Q e y) → Bridge Q Q D → sc_pair Q M N → co_overlap Q D M →
  rs_natural Q D M
```

### co_every

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M N G : X → X → Prop}, co_process Q e o G → Bridge Q
  Q D → co_trials Q e o D → sc_pair Q M N → rs_natural Q D M
```

### co_probes

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G : X → X → Prop}, co_process Q e o G → Bridge Q Q D
  → co_trials Q e o D → sc_turn Q D
```

### co_one

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G → ∃ f D, ¬Origin
  Q f ∧ sx_quiet Q e f ∧ sc_turn Q D ∧ D f e
```

### co_universal

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {D G H J : X → X → Prop}, co_process Q e o G →
  Bridge Q Q D → co_trials Q e o D → sc_pair Q H J → Chain (Chain D H) (Chain D H) x y → Chain
  (Chain D D) (Chain H H) x z → ∀ (k : X), Q y k ↔ Q z k
```

### co_two_pairs

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {D G H J T : X → X → Prop}, co_process Q e o G →
  sc_pair Q D T → sc_pair Q H J → Chain (Chain D H) (Chain D H) x y → Chain (Chain D D) (Chain H
  H) x z → SameRow Q y z
```


## Reconstruction

### co_plane

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop}, co_process Q e o M → ∃ Y R G E I O,
  Bridge Q R G ∧ (∀ (p q : Y), SameRow R p q → p = q) ∧ DistinctAxis Q e ∧ G e E ∧ G o O ∧ Spine R
  E I O ∧ Anchor R E
```

### co_unit

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a t : X}, Spine Q e f o → Anchor Q e → ct_axis Q e o → (∀
  (x y : X), SameRow Q x y → x = y) → (∀ (D M N : X → X → Prop), sc_pair Q D D → sc_pair Q M N →
  rs_natural Q D M) → Radial Q e t → UnitFactor Q e f a → CommutesAt Q e f t a
```

### co_abelian

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Spine Q e f o → (∀ {t a : X}, Radial Q e t →
  UnitFactor Q e f a → CommutesAt Q e f t a) → Abelian Q e f
```

### co_roots

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X
  → Y → Prop} {E I O : Y}, co_process Q e o G → Bridge Q R F → F e E → F o O → (∀ (a b : Y),
  SameRow R a b → a = b) → Spine R E I O → ∀ {a : Y}, Radial R E a → ∃ t, Times R E I t t a
```

### co_start

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X
  → Y → Prop} {E I O : Y}, co_process Q e o G → Bridge Q R F → F e E → F o O → (∀ (a b : Y),
  SameRow R a b → a = b) → Spine R E I O → Anchor R E → Start R E I O ∧ rl_round R E O
```

### co_return

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G → ir_base Q e o ∧
  sc_cycle Q e o
```

### co_answers

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G → er_answers Q e
  o
```


## Return and its reconstruction rules

### co_motion

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop}, co_process Q e o G ↔ gr_return Q e o
  G
```

### co_marked

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop}, co_test Q e o D M ↔ er_test Q e o
  D M
```

### co_projective

```lean
∀ {X : Type} {Q : X → X → Prop}, co_datum Q ↔ pj_datum Q
```

### co_solution

```lean
∀ {X : Type} {Q : X → X → Prop}, co_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

### co_equation

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L ↔ (∃ o D M, co_test Q e o D M) ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### co_unique

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {D M H J : X → X → Prop}, co_test Q e o D M →
  co_test Q a b H J → o = b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧ ∀ (x y z : X), D x y → H x z → SameRow
  Q y z
```

### co_record

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop}, rf_solution
  Q e K L → ∀ (n m : Nat), fold_record K n (fold_record L m ((∃ o D M, co_test Q e o D M ∧
  Equivalent (ProbeHit Q D) (Links K) ∧ tr_step (ProbeHit Q D) e o M ∧ (sc_read (ProbeHit Q D) e o
  fun H => Chain H H) ∧ ∀ (x : X) (i : Nat), ∃ j y t, (j = i + 1 ∨ j = i + 2) ∧ gr_path M x j y ∧
  Radial (ProbeHit Q D) e t ∧ ProbeHit Q D y t ∧ ∀ (z : X), gr_past (ProbeHit Q D) M x i z →
  ¬ProbeHit Q D z t) ∧ (∃ a D M, co_test (Links K) e a D M) ∧ (∃ b D M, co_test (Links L) e b D M)
  ∧ Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧ (∀ (Y : Type) (R : Y → Y → Prop),
  co_datum R ↔ pj_datum R) ∧ (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
  rf_solution R E A B ↔ (∃ O D M, co_test R E O D M) ∧ Agree A (Dual R E true) ∧ Agree B (Dual R E
  false)) ∧ (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (M : Y → Y → Prop), co_process R E O M ↔
  er_process R E O M) ∧ ∀ (j : Nat) (P : Prop), (fold_record K j P ↔ P) ∧ (fold_record L j P ↔
  P)))
```


## Single targets and temperature

### co_single_iff

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → (co_single Q e o ↔ ∃ M, co_process Q
  e o M)
```

### co_target_iff

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X}, Start Q e f o → Radial Q e a → (co_target Q e o a ↔
  ∃ t, Times Q e f t t a)
```

### co_negative

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  (co_target (Links K) e o a ↔ ordered_cycle K)
```

### co_phase

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  co_target (Links K) e o a → ∃ i, AxialPhase (Links K) e f o i
```

### co_balance

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  ((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧ ∀ (x : X), ∃ w, Response K e f
  x 3 2 w)
```

### co_thermal

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  ((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧ ∀ (x : X), ∃ n m w, 0 < m ∧ m +
  m < n + n + 1 ∧ Response K e f x (n + n + 1) (m + m) w)
```

### co_at_ceiling

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  ((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧ ∀ (x : X) (N : Nat), ∃ k, N ≤ k
  ∧ ∃ w, Response K e f x (2 ^ (k + 1) + 1) (2 ^ (k + 1)) w)
```

### co_closure

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → ((∃ M, co_process (Links K) e
  o M) ↔ cl_full K)
```

### co_balance_record

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a : X}, ReturnsAt K e f o → Plus (Links K) e f e a o →
  ∀ (n : Nat), fold_record K n (((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧ ∀
  (x : X), ∃ w, Response K e f x 3 2 w) ∧ ((∃ M, co_process (Links K) e o M) ↔ cl_full K) ∧
  (co_target (Links K) e o a → ∃ i, AxialPhase (Links K) e f o i))
```


## Counterexamples and limits

### co_real_gap

```lean
∃ X K e f o a M, ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧ ex_shift (Links K) e o M ∧
  er_fresh (Links K) e M ∧ Expands K K ∧ (∀ (u : X), dg_uniform K u ↔ u = e) ∧ (∀ (x : X), ∃ w,
  Response K e f x 3 2 w) ∧ (∀ (D H J : X → X → Prop), sc_pair (Links K) D D → sc_pair (Links K) H
  J → co_overlap (Links K) D H) ∧ ¬co_target (Links K) e o a ∧ ¬∃ M, co_process (Links K) e o M
```

### co_skew_gap

```lean
∃ X K e f o a i M, ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧ ex_shift (Links K) e o M ∧
  er_fresh (Links K) e M ∧ Expands K K ∧ (∀ (u : X), dg_uniform K u ↔ u = e) ∧ (∀ (D H J : X → X →
  Prop), sc_pair (Links K) D D → sc_pair (Links K) H J → co_overlap (Links K) D H) ∧ co_target
  (Links K) e o a ∧ AxialPhase (Links K) e f o i ∧ (∀ (n m : Nat), Decays K e f n m ↔ m < n) ∧ (∀
  (x : X) (n : Nat), ∃ w, Response K e f x (n + 2) 1 w) ∧ (∀ (n m : Nat) (w : X), ¬Response K e f
  e (n + n + 1) (m + m) w) ∧ ¬∃ M, co_process (Links K) e o M
```

### co_examples

```lean
∃ X Y K C e f d E F b, co_datum (Links K) ∧ co_datum (Links C) ∧ rf_solution (Links K) e K
  (cs_face_other K) ∧ rf_solution (Links C) E C (cs_face_other C) ∧ Plus (Links K) e f e e d ∧
  Plus (Links C) E F E E b ∧ ¬bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C)
  (cs_face_other C) b
```

### co_missing

```lean
∃ X Q e f o i, co_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧ hr_unbounded Q e
  f ∧ ¬(hr_hit Q e o ∧ sd_fixed Q e f o)
```

## Definitions reached from the formal input

Each definition below is reached by unfolding the input alone. Short names are for readability. Full names and their exact owners appear in the [audit](coherence-audit.json).

### co_datum

`ReturnCoDatum`

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o D M, co_test Q e o D M
```

### Aligned

`NativePencilOrbitBase`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

### Chain

`NativeStateSymmetryGroup`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} D M x z => ∃ y, D x y ∧ M y z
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

### co_overlap

`ReturnCoTest`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q D H => ∃ x y z k, Chain (Chain D H) (Chain D H) x y ∧ Chain (Chain D D) (Chain H H) x z
  ∧ Q y k ∧ Q z k
```

### co_process

`ReturnCoTest`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => (∀ (x y : X), Q x y → Q y x) ∧ ex_shift Q e o M ∧ er_fresh Q e M ∧ (∀ (x : X),
  ∃ t, Radial Q e t ∧ Radial Q x t) ∧ co_turns Q e o ∧ ∀ (D : X → X → Prop), sc_pair Q D D →
  co_trials Q e o D
```

### co_test

`ReturnCoDatum`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q e o D M => (∀ (x y : X), Q x y → Q y x) ∧ sc_pair Q D D ∧ co_process (ProbeHit Q D) e o
  M
```

### co_trials

`ReturnCoTest`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o D => ∀ (a : X), Radial Q e a → a = o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a
  ∧ S a ∧ Q a k ∧ (∀ (z : X), S z → Q z k → z = a) ∧ co_overlap Q D H
```

### co_turns

`ReturnCoTest`

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (x : X), ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ ∃ f D, sx_quiet Q e f
  ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D
```

### er_fresh

`ReturnEdgeGrowth`

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
fun {X} Q e M => ∀ (x : X), Radial Q e x → ∃ y k, (∀ (P : X → Prop), P x → (∀ (u v : X), P u → M u
  v → P v) → P y) ∧ Q y k ∧ ¬Q x k
```

### ex_shift

`ReturnExcProjection`

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
fun {X} Q e o M => Parallel Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### ge_walk

`ReturnGeoWalk`

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q e M S a => ∀ (P : (X → Prop) → X → Prop), (∀ (x : X), M e x → P (sx_quiet Q e) x) → (∀
  (A : X → Prop) (x y : X), P A x → M x y → P (sx_next Q A) y) → P S a
```

### sc_pair

`SymmetryCorePair`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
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
