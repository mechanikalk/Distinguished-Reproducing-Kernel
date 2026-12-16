# What enters the joint comparison

The 19 names in `Start` consist of 15 definitions and four structures. The constructor of `WeakSketch` carries ten fields. `Commute` and `ContactUnit` bring the total to twelve claims. Reconstructing the table also uses agreement with `Build`. See [the separate readings](fold/JointFold.lean#L69).

This list follows references in Lean types and defining expressions, including the constructors of inductive declarations. It counts the vocabulary of formulas. It does not count independent conditions or infer which conditions are necessary. Only names in `Concise` are followed here. Proofs and external terms belong to the [kernel inventory](joint-closure.json).

## The original presentation

| Name | Kind | Other names used directly |
|---|---|---|
| `Bridge` | structure | — |
| `CommonNeighbor` | definition | — |
| `Commute` | definition | `Generation.Parallel`, `Origin`, `SameRow` |
| `ContactUnit` | definition | `Turn` |
| `Corner` | definition | `Same` |
| `Detects` | definition | `Origin`, `Radial` |
| `Direction.Homogeneous` | definition | `Bridge`, `Radial` |
| `DistinctAxis` | definition | `Radial`, `SameRow` |
| `Generation.Parallel` | structure | `Origin`, `Same` |
| `Generation.Slide` | structure | `Generation.Parallel`, `Same` |
| `OrbitPlane.ExchangeAxes` | definition | `Bridge`, `Corner`, `Radial` |
| `Origin` | definition | — |
| `Radial` | definition | — |
| `Same` | definition | `Radial` |
| `SameRow` | definition | — |
| `Start` | definition | `Commute`, `ContactUnit`, `WeakSketch` |
| `Turn` | definition | `Generation.Parallel`, `Origin`, `SameRow` |
| `WeakPivotMoves` | definition | `CommonNeighbor`, `Generation.Parallel`, `Origin`, `Radial` |
| `WeakSketch` | structure | `Detects`, `Direction.Homogeneous`, `DistinctAxis`, `Generation.Slide`, `OrbitPlane.ExchangeAxes`, `Origin`, `Radial`, `Same`, `WeakPivotMoves` |

## Comparison with other formulas

The 17 formulas below reach 353 distinct declarations in total. The counts overlap and include each formula itself. For example, `Start` reaches 23 declarations when the four constructors are counted separately. The full names, definitions, types, and immediate references are in [joint-inputs.json](joint-inputs.json).

| Formula | All declarations reached |
|---|---:|
| `Start` | 23 |
| `DiagonalClosed` | 41 |
| `Joint.joint_bound` | 38 |
| `Temperature.Decays` | 31 |
| `Positive.positive_four` | 13 |
| `Temperature.Response` | 13 |
| `ReturnsAt` | 57 |
| `WholeComparison` | 62 |
| `ScriptSign.script_sign_history` | 10 |
| `Joint.joint_tests` | 39 |
| `Joint.joint_trace` | 36 |
| `Range.Fixed` | 4 |
| `Range.Unique` | 5 |
| `VerifiedBit` | 8 |
| `Range.Early` | 13 |
| `Repeat.Law` | 97 |
| `Flow.ClosedTable` | 202 |

## Formulas for inspection

These are Lean pretty prints with namespace prefixes shortened and line breaks adjusted for reading. Structures are displayed by their constructor types. Use `python3 -B joint_inputs.py --query NAME` for any name.

### `Start`

```lean
fun {X} Q e f o => WeakSketch Q e f o ∧ Commute Q ∧ ContactUnit Q e
```

### `DiagonalClosed`

```lean
fun {X} Q K e f o => Expansion Q K e f o (K e e) ∧ Recognized K Q
```

### `Joint.joint_bound`

```lean
fun {X} K e f o => ∀ (d : X), K e e d → ∃ a w t i k, Temperature.Shell K e f e d a ∧
  Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e ∧ Times (Links K) e f a w t ∧
  Projective.metric (Links K) e Bool.true o e i k ∧ NormBelow (Links K) e f t i
```

### `Temperature.Decays`

```lean
fun {X} K e f a b => ∀ (m : X), Projective.Mark (Links K) e m → ∃ n, ∀ (i : Nat), n ≤ i → ∀ (x :
  X), Temperature.Front K i x → ∀ (d g z v u : X), Temperature.Shell K e f x d g → Times (Links
  K) e f m g z → Power (Links K) e f z b v → Power (Links K) e f d a u → NormLess (Links K) e v
  u
```

### `Positive.positive_four`

```lean
fun {X} K e f o => ∃ m L d, Plus (Links K) e f e m o ∧ Positive.positive_mix K e f L ∧ L o o e ∧
  L o e e ∧ L o m e ∧ L e e d ∧ K e e d
```

### `Temperature.Response`

```lean
fun {X} K e f x a b w => SquareValue (Links K) e f w ∧ ∃ d u v, K x x d ∧ Power (Links K) e f d
  a u ∧ Power (Links K) e f w b v ∧ Times (Links K) e f u v e
```

### `ReturnsAt`

```lean
fun {X} K e f o => Trial K e f o ∧ Seed.Agree K (SaturatedRead K e f (JointRead K e f o))
```

### `WholeComparison`

```lean
fun {X} K => MatchesAll K (FullReply K)
```

### `ScriptSign.script_sign_history`

```lean
fun {X} K => ∀ (S : (X → X → Prop) × (X → X → Prop) → Prop), Release.Batch S → (∃ m, S m) → (∀
  (m : (X → X → Prop) × (X → X → Prop)), S m → LinkedPair K m.fst m.snd) → ∃ A B, LinkedPair K A
  B ∧ ¬S (A, B) ∧ ∃ m, S m ∧ (∀ (x y : X), m.fst x y → ∃ z, A x z ∧ A z y) ∧ ∀ (x y : X), m.snd
  x y → ∃ z, B x z ∧ B z y
```

### `Joint.joint_tests`

```lean
fun {X} {Q} {e f o} p compact D => have one := PolarCode.polar_code_one Q e; have z :=
  PolarCode.polar_code_zero p; ∀ (x a y b : PolarCode.polar_code_carrier Q e ×
  PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e), D x a → D y b → y =
  (one, z, z) ∨ y = (z, one, z) ∨ y = (z, z, one) → Joint.joint_read p compact x a y b
```

### `Joint.joint_trace`

```lean
fun {X} {Q} {e f o} p D T => have one := PolarCode.polar_code_one Q e; have z :=
  PolarCode.polar_code_zero p; ∃ q a b u v w j, D (one, z, z) q ∧ ¬Ordered.ordered_eq2 q.snd (z,
  z) ∧ D q a ∧ T q b ∧ T a u ∧ D b v ∧ T b w ∧ D a j ∧ Ordered.ordered_eq2 u.snd v.snd ∧
  Ordered.ordered_eq2 w.snd (Ordered.ordered_scale p (PolarCode.polar_code_neg p one) j.snd)
```

### `Range.Fixed`

```lean
fun {X} K S => (∃ x, S x) ∧ ∀ (x : X), S x ↔ Range.Hull K (Growth.Step K S) x
```

### `Range.Unique`

```lean
fun {X} K => ∀ (S T : X → Prop), Range.Fixed K S → Range.Fixed K T → ∀ (x : X), S x ↔ T x
```

### `VerifiedBit`

```lean
fun {X} K P => ∃ x, ReadsBit K P x ∧ AtUnit K x
```

### `Range.Early`

```lean
fun {X} K P => ∃ x, Growth.Stage K 1 x ∧ ReadsBit K P x ∧ AtUnit K x ∧ ∀ (S : X → Prop),
  Range.Fixed K S → S x
```

### `Repeat.Law`

```lean
fun {X} K e f o => Repeat.Reports K e o ∧ EdgeTest.LocalEdges K e f ∧ OrbitEquation K e f o ∧ ∃
  j U, Driven.Script (Links (Common.Shared K e)) j U
```

### `Flow.ClosedTable`

```lean
fun {X} K => Seed.Populated K ∧ (∀ (o u e a : X), ConstantRow K o e → ConstantRow K u a → e = a)
  ∧ (∀ (o e : X), ConstantRow K o e → ∃ f i, Flow.Ready (Seed.TableEdges K) e f i) ∧ Seed.Agree
  K (Seed.Recompute K)
```

### `Bridge.mk`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}, (∀ (x : X), ∃ y, G x y)
  → (∀ (y : Y), ∃ x, G x y) → (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge
  Q R G
```

### `CommonNeighbor`

```lean
fun {X} Q x y => ∃ t, Q x t ∧ Q y t
```

### `Commute`

```lean
fun {X} Q => ∀ (o : X), Origin Q o → ∀ (M N : X → X → Prop), Generation.Parallel Q M →
  Generation.Parallel Q N → M o o → N o o → ∀ (x a b u v : X), M x a → N x b → M b u → N a v →
  SameRow Q u v
```

### `ContactUnit`

```lean
fun {X} Q a => ∃ D b, Turn Q D ∧ D a b ∧ Q a b
```

### `Corner`

```lean
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

### `Detects`

```lean
fun {X} Q e f => ∀ (x : X), (∀ (t : X), Radial Q e t ∨ Radial Q f t → ¬Q x t) → Origin Q x
```

### `Direction.Homogeneous`

```lean
fun {X} Q e => ∀ (x : X), ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y ∧ ∀ (z : X), S z y → ¬x ≠ z
```

### `DistinctAxis`

```lean
fun {X} Q e => ∀ {x y : X}, Radial Q e x → SameRow Q y x → y = x
```

### `Generation.Parallel.mk`

```lean
∀ {X : Type} {Q M : X → X → Prop}, (∀ (x : X), ∃ y, M x y) → (∀ (y : X), ∃ x, M x y) → (∀ {k x y
  u v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) → Generation.Parallel Q
  M
```

### `Generation.Slide.mk`

```lean
∀ {X : Type} {Q : X → X → Prop} {k : X} {M : X → X → Prop}, Generation.Parallel Q M → (∀ {x y :
  X}, M x y → Same Q k x y) → Generation.Slide Q k M
```

### `OrbitPlane.ExchangeAxes`

```lean
fun {X} Q e f => ∃ S, Bridge Q Q S ∧ S e f ∧ S f e ∧ ∀ {k x : X}, Corner Q e f k → Radial Q k x
  → S x x
```

### `Origin`

```lean
fun {X} P x => ∀ (y : X), ¬P x y
```

### `Radial`

```lean
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

### `Same`

```lean
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

### `SameRow`

```lean
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

### `Turn`

```lean
fun {X} Q D => Generation.Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧ (∀ (x y z : X), D x y → D y
  z → SameRow Q x z) ∧ ¬∀ (x y : X), D x y → SameRow Q x y
```

### `WeakPivotMoves`

```lean
fun {X} Q e o => ∀ (a : X), Radial Q e a → ¬Origin Q a → ∃ M, Generation.Parallel Q M ∧ M o o ∧
  M e a ∧ ∀ (x y : X), M x y → (¬CommonNeighbor Q e x ↔ ¬CommonNeighbor Q a y)
```

### `WeakSketch.mk`

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Origin Q o → ¬Origin Q e → (∀ {a x : X}, Radial Q e
  a → Q a x → Q x a) → DistinctAxis Q e → Detects Q e f → OrbitPlane.ExchangeAxes Q e f →
  Direction.Homogeneous Q e → (∃ M, Generation.Slide Q f M ∧ M o e) → (∀ (x : X), ∃ a, Radial Q
  e a ∧ Same Q e a x) → WeakPivotMoves Q e o → WeakSketch Q e f o
```
