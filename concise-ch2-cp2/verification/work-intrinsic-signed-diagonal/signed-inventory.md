# Signed diagonal reproduction in Lean

The 16 new modules contain 71 theorems and 6 definitions. Every declaration has an empty axiom list. Each theorem retains the hypotheses shown in its type. Recording a proof at every finite depth still uses the stated whole comparison condition.

The [combined inventory](signed-closure.json) covers 15,751 submitted declarations including 11,929 theorem statements. The [kernel replay](signed-audit.json) also generated 252 additional recursors. These are counted separately.

The 42 earlier reports in [the historical comparison](JointAdjoints.zip) contain 4,979 theorem names outside this replay. Of those, 2,718 had axiom dependencies in the earlier reports. This comparison uses declaration names only. It does not establish equivalence of proofs or coverage of the entire project.

The inherited types come from [the pinned contact archive](ContactSelection.zip). The index shortens the common namespace prefix and normalizes whitespace. The JSON preserves the original Lean pretty-printed types.

| Module | Theorems | Definitions |
|---|---:|---:|
| [SignedDiagBatch](#signeddiagbatch) | 7 | 0 |
| [SignedDiagBinary](#signeddiagbinary) | 5 | 0 |
| [SignedDiagCommute](#signeddiagcommute) | 5 | 1 |
| [SignedDiagConserve](#signeddiagconserve) | 3 | 1 |
| [SignedDiagCycle](#signeddiagcycle) | 3 | 1 |
| [SignedDiagEntry](#signeddiagentry) | 6 | 0 |
| [SignedDiagGap](#signeddiaggap) | 3 | 0 |
| [SignedDiagNative](#signeddiagnative) | 3 | 1 |
| [SignedDiagNegative](#signeddiagnegative) | 4 | 0 |
| [SignedDiagPair](#signeddiagpair) | 5 | 0 |
| [SignedDiagRadius](#signeddiagradius) | 5 | 0 |
| [SignedDiagRaw](#signeddiagraw) | 4 | 1 |
| [SignedDiagSelect](#signeddiagselect) | 5 | 0 |
| [SignedDiagSigns](#signeddiagsigns) | 4 | 0 |
| [SignedDiagSkew](#signeddiagskew) | 6 | 1 |
| [SignedDiagSymmetry](#signeddiagsymmetry) | 3 | 0 |

## SignedDiagBatch

### [`sd_batch_max`](SignedDiagBatch.lean#L34) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {S : X → Prop}, ReturnsAt K e f o → UnitCoverage
  (Links K) → Release.Batch S → (∃ x, S x) → ∃ m, S m ∧ ∀ (x : X), S x → Range.Precedes K x m
```

### [`sd_batch_extend`](SignedDiagBatch.lean#L73) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {S : X → Prop}, ReturnsAt K e f o → UnitCoverage
  (Links K) → Release.Batch S → (∃ x, S x) → ∃ m d, S m ∧ K m m d ∧ ¬S d ∧ (∀ (z : X), Growth.Step K
  S z → Range.Precedes K z d) ∧ (∀ (x : X), S x → History.Visible K e f d x) ∧ ∀ (L : X → X → X →
  Prop), FullReply K L → Seed.Agree K L ∧ L m m d
```

### [`sd_batch_pair`](SignedDiagBatch.lean#L90) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X}, ReturnsAt K e f o → K x y e → (∃ d, Growth.Step
  K (fun z => z = x ∨ z = y) d ∧ ∀ (z : X), Growth.Step K (fun z => z = x ∨ z = y) z →
  Range.Precedes K z d) → Range.Precedes K x y ∨ Range.Precedes K y x
```

### [`sd_batch_cover`](SignedDiagBatch.lean#L112) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (∀ (x y : X), Range.Hull K
  (Growth.Stage K 1) x → Range.Hull K (Growth.Stage K 1) y → K x y e → ∃ d, Growth.Step K (fun z =>
  z = x ∨ z = y) d ∧ ∀ (z : X), Growth.Step K (fun z => z = x ∨ z = y) z → Range.Precedes K z d) →
  UnitCoverage (Links K)
```

### [`sd_batch_iff`](SignedDiagBatch.lean#L147) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (UnitCoverage (Links K) ↔ ∀ (S
  : X → Prop), Release.Batch S → (∃ x, S x) → (∀ (x : X), S x → Range.Hull K (Growth.Stage K 1) x) →
  ∃ d, Growth.Step K S d ∧ ∀ (z : X), Growth.Step K S z → Range.Precedes K z d)
```

### [`sd_batch_history`](SignedDiagBatch.lean#L165) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (ScriptSign.script_sign_history
  K ↔ (∃ x, Ordered.ordered_grows K x) ∧ ∀ (S : X → Prop), Release.Batch S → (∃ x, S x) → (∀ (x :
  X), S x → Range.Hull K (Growth.Stage K 1) x) → ∃ d, Growth.Step K S d ∧ ∀ (z : X), Growth.Step K S
  z → Range.Precedes K z d)
```

### [`sd_batch_fixed`](SignedDiagBatch.lean#L173) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {S : X → Prop}, ReturnsAt K e f o → Range.Fixed K S
  → (UnitCoverage (Links K) ↔ ∀ (T : X → Prop), Release.Batch T → (∃ x, T x) → (∀ (x : X), T x → S
  x) → ∃ m d, T m ∧ K m m d ∧ S d ∧ ¬T d ∧ (∀ (z : X), Growth.Step K T z → Range.Precedes K z d) ∧
  (∀ (x : X), T x → History.Visible K e f d x) ∧ ∀ (L : X → X → X → Prop), FullReply K L →
  Seed.Agree K L ∧ L m m d)
```


## SignedDiagBinary

### [`sd_binary_other`](SignedDiagBinary.lean#L35) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o → Covers M →
  Joint.sd_commutes K M → (∀ {x y u v : X}, M x u → N y v → (Links K x y ↔ Links K u v)) →
  Joint.sd_commutes K N
```

### [`sd_binary_origin`](SignedDiagBinary.lean#L52) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {x u : X} {M N : X → X → Prop}, Covers N → (∀ {x y u v : X}, M x
  u → N y v → (Links K x y ↔ Links K u v)) → M x u → (Concise.NativeIncidencePlane.Origin (Links K)
  x ↔ Concise.NativeIncidencePlane.Origin (Links K) u)
```

### [`sd_binary_parallel`](SignedDiagBinary.lean#L63) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o → Covers M →
  Covers N → Joint.sd_commutes K M → (∀ {x y u v : X}, M x u → N y v → (Links K x y ↔ Links K u v))
  → Generation.Parallel (Links K) M
```

### [`sd_binary_scale`](SignedDiagBinary.lean#L85) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y z : X} {M N : X → X → Prop}, ReturnsAt K e f o →
  Covers M → Covers N → Joint.sd_commutes K M → (∀ {x y u v : X}, M x u → N y v → (Links K x y ↔
  Links K u v)) → M e z → M x y → ProjectiveScale (Links K) e z x y
```

### [`sd_binary_square`](SignedDiagBinary.lean#L94) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d z : X} {M N : X → X → Prop}, ReturnsAt K e f o → Covers
  M → Covers N → Joint.sd_commutes K M → (∀ {x y u v : X}, M x u → N y v → (Links K x y ↔ Links K u
  v)) → M e z → M z d → Concise.NativeIncidencePlane.Times (Links K) e f z z d
```


## SignedDiagCommute

### [`sd_commutes`](SignedDiagCommute.lean#L34) · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop
```

### [`sd_commute_rows`](SignedDiagCommute.lean#L38) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b : X}, ReturnsAt K e f o → (∀ (y d : X), K a y d ↔ K b
  y d) → Concise.NativeIncidenceDiagram.LocalBook.SameRow (Links K) a b
```

### [`sd_commute_transpose`](SignedDiagCommute.lean#L46) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y u v : X}, ReturnsAt K e f o → (∀ (d : X), K x y d ↔ K
  u v d) → ∀ (d : X), K y x d ↔ K v u d
```

### [`sd_commute_linked`](SignedDiagCommute.lean#L62) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o → LinkedPair
  K M N → Joint.sd_commutes K M
```

### [`sd_commute_other`](SignedDiagCommute.lean#L78) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o → Covers M →
  Joint.sd_commutes K M → (∀ {x y u v : X}, M x u → N y v → ∀ (d : X), K x y d ↔ K u v d) →
  Joint.sd_commutes K N
```

### [`sd_commute_origin`](SignedDiagCommute.lean#L92) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x u : X} {M N : X → X → Prop}, ReturnsAt K e f o → Covers
  N → (∀ {x y u v : X}, M x u → N y v → ∀ (d : X), K x y d ↔ K u v d) → M x u →
  (Concise.NativeIncidencePlane.Origin (Links K) x ↔ Concise.NativeIncidencePlane.Origin (Links K)
  u)
```


## SignedDiagConserve

### [`sd_conserve_iff`](SignedDiagConserve.lean#L34) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o →
  (LinkedPair K M N ↔ Covers M ∧ Covers N ∧ Joint.sd_commutes K M ∧ ∀ {x y u v : X}, M x u → N y v →
  (Links K x y ↔ Links K u v))
```

### [`sd_conserve_dual`](SignedDiagConserve.lean#L60) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y u v : X} {M N : X → X → Prop} {L : X → X → X → Prop},
  OrbitPlane.Polar.Partners K L e f o → Covers M → Covers N → Joint.sd_commutes K M → (∀ {x y u v :
  X}, M x u → N y v → (Links K x y ↔ Links K u v)) → M x u → N y v → ∀ (d : X), (K x y d ↔ K u v d)
  ∧ (K y x d ↔ K v u d) ∧ (L x y d ↔ L u v d) ∧ (L y x d ↔ L v u d)
```

### [`sd_reproduce`](SignedDiagConserve.lean#L73) · definition

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [`sd_conserve_history`](SignedDiagConserve.lean#L78) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → (Joint.sd_reproduce K L ↔ ScriptSign.script_sign_history K)
```


## SignedDiagCycle

### [`sd_axis_checks`](SignedDiagCycle.lean#L43) · definition

```lean
{X : Type} → {Q : X → X → Prop} → {e f o : X} → OrbitPlane.Spine Q e f o → Bool →
  (PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e ×
  PolarCode.polar_code_carrier Q e → PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier
  Q e × PolarCode.polar_code_carrier Q e → Prop) → Prop
```

### [`sd_cycle_iff`](SignedDiagCycle.lean#L52) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o), Ordered.ordered_cycle K ↔ ∃
  B C, (∀ (x : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), ∃ y, B x y) ∧ (∀ (x : PolarCode.polar_code_carrier
  (Links K) e × PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K)
  e), ∃ y, C x y) ∧ Joint.sd_axis_checks (ReturnsAt.spine r) false B ∧ Joint.sd_axis_checks
  (ReturnsAt.spine r) true C ∧ Joint.joint_trace (ReturnsAt.spine r) B C
```

### [`sd_cycle_recover`](SignedDiagCycle.lean#L66) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o) {B C :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e → PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e → Prop}, (∀ (x
  : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), ∃ y, B x y) → (∀ (x : PolarCode.polar_code_carrier
  (Links K) e × PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K)
  e), ∃ y, C x y) → Joint.sd_axis_checks (ReturnsAt.spine r) false B → Joint.sd_axis_checks
  (ReturnsAt.spine r) true C → Joint.joint_trace (ReturnsAt.spine r) B C → have p := ReturnsAt.spine
  r; (∀ (x a y d : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K)
  e × PolarCode.polar_code_carrier (Links K) e), B x a → B y d → Joint.joint_read p false x a y d) ∧
  (∀ (x a y d : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e
  × PolarCode.polar_code_carrier (Links K) e), C x a → C y d → Joint.joint_read p true x a y d) ∧ ∃
  v i, ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero p, PolarCode.polar_code_zero p) ∧
  Ordered.ordered_phase p i ∧ (∀ (x y : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e), B x y →
  Ordered.ordered_eq3 y (Ordered.ordered_boost p v x)) ∧ (∀ (x y : PolarCode.polar_code_carrier
  (Links K) e × PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K)
  e), C x y → Ordered.ordered_eq3 y (Ordered.ordered_act p i (Ordered.ordered_boost p v x))) ∧
  Ordered.ordered_products p (Ordered.ordered_scale p i) ∧ ∀ (vs : List
  (PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e)) (x :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), Ordered.ordered_eq3 (List.foldr (fun w =>
  Ordered.ordered_compact p (Ordered.ordered_scale p i w)) x vs) (Ordered.ordered_act p (List.foldr
  (fun x => PolarCode.polar_code_mul p i) (PolarCode.polar_code_one (Links K) e) vs) (List.foldr
  (Ordered.ordered_boost p) x vs))
```

### [`sd_cycle_real`](SignedDiagCycle.lean#L89) · theorem

```lean
∃ X K e f o r, have p := ReturnsAt.spine r; let A := PolarCode.polar_code_carrier (Links K) e; let Y
  := A × A × A; WholeComparison K ∧ (∃ v, ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero p,
  PolarCode.polar_code_zero p) ∧ ¬Ordered.ordered_eq3 (Ordered.ordered_boost p v
  (PolarCode.polar_code_zero p, v)) (Ordered.ordered_compact p v (PolarCode.polar_code_zero p, v)) ∧
  ∀ (s t skew : Bool), have G := Joint.joint_generator p s v; have H := bif t then
  Joint.joint_positive p else Joint.joint_negative p; (∀ (x y : PolarCode.polar_code_carrier (Links
  K) e × PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e),
  PolarCode.polar_code_eq (H (G x) y) (bif skew then PolarCode.polar_code_neg p (H x (G y)) else H x
  (G y))) ↔ skew = bif s then t else !t) ∧ (¬∃ B C, (∀ (x : Y), ∃ y, B x y) ∧ (∀ (x : Y), ∃ y, C x
  y) ∧ Joint.sd_axis_checks p false B ∧ Joint.sd_axis_checks p true C ∧ Joint.joint_trace p B C) ∧
  ¬Joint.sd_probe_repeat (Links K) e
```


## SignedDiagEntry

### [`sd_entry_iff`](SignedDiagEntry.lean#L35) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → (Joint.sd_reproduce K L ↔ Joint.sd_skew_cover K ∧ ∀ (S : X → Prop), Release.Batch S → (∃
  x, S x) → (∀ (x : X), S x → Range.Hull K (Growth.Stage K 1) x) → ∃ d, Growth.Step K S d ∧ ∀ (z :
  X), Growth.Step K S z → Range.Precedes K z d)
```

### [`sd_entry_pair`](SignedDiagEntry.lean#L43) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → (∃ x, Ordered.ordered_grows K x) → (Joint.sd_reproduce K L ↔ ∀ (x y : X), Range.Hull K
  (Growth.Stage K 1) x → Range.Hull K (Growth.Stage K 1) y → K x y e → ∃ d, Growth.Step K (fun z =>
  z = x ∨ z = y) d ∧ ∀ (z : X), Growth.Step K (fun z => z = x ∨ z = y) z → Range.Precedes K z d)
```

### [`sd_entry_fold`](SignedDiagEntry.lean#L60) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (n : Nat), ReturnsAt K e f o ∧
  ScriptSign.script_sign_history K ↔ Joint.fold_record K n (Joint.contact_least (Links K) K e f o) ∧
  Joint.fold_record K n (Joint.sd_reproduce K (Seed.Dual (Links K) e false))
```

### [`sd_entry_record`](SignedDiagEntry.lean#L71) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → Joint.sd_probe_repeat Q e → have A :=
  Seed.Dual Q e true; have B := Seed.Dual Q e false; ∀ (n : Nat), Joint.fold_record A n (Start Q e f
  o) ∧ Joint.fold_record A n (Joint.sd_probe_repeat Q e) ∧ Joint.fold_record A n (Joint.sd_reproduce
  A B) ∧ Joint.fold_record A n (Joint.contact_least Q A e f o) ∧ Joint.fold_record A n (∀ (m : Nat)
  (P : Prop), Joint.fold_record A m P ↔ P)
```

### [`sd_entry_exists`](SignedDiagEntry.lean#L82) · theorem

```lean
∃ X K L e f o, OrbitPlane.Polar.Partners K L e f o ∧ WholeComparison K ∧ Start (Links K) e f o ∧
  Joint.sd_probe_repeat (Links K) e ∧ Joint.sd_reproduce K L ∧ Joint.sd_skew_cover K ∧ ¬Repeat.Law K
  e f o ∧ ∀ (n : Nat), Joint.fold_record K n (Joint.sd_reproduce K L)
```

### [`sd_entry_miss`](SignedDiagEntry.lean#L96) · theorem

```lean
∃ X K L e f o, OrbitPlane.Polar.Partners K L e f o ∧ WholeComparison K ∧ Range.Unique K ∧
  Release.Expands K K ∧ History.Continues K e f o ∧ Positive.positive_return K e f ∧
  Ordered.ordered_grows K e ∧ Ordered.ordered_cycle K ∧ Joint.contact_least (Links K) K e f o ∧
  Joint.sd_skew_cover K ∧ (∀ (i j : Nat), Temperature.Decays K e f i j ↔ j < i) ∧
  ¬Joint.sd_probe_repeat (Links K) e ∧ ¬Joint.sd_reproduce K L ∧ ¬∀ (S : X → Prop), Release.Batch S
  → (∃ x, S x) → (∀ (x : X), S x → Range.Hull K (Growth.Stage K 1) x) → ∃ d, Growth.Step K S d ∧ ∀
  (z : X), Growth.Step K S z → Range.Precedes K z d
```


## SignedDiagGap

### [`sd_gap_least`](SignedDiagGap.lean#L32) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (∃ x, Ordered.ordered_grows K
  x) → Joint.contact_least (Links K) K e f o
```

### [`sd_gap_coverage`](SignedDiagGap.lean#L54) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (∃ x, Ordered.ordered_grows K
  x) → (Joint.contact_repeat (Links K) ↔ UnitCoverage (Links K))
```

### [`sd_gap_example`](SignedDiagGap.lean#L61) · theorem

```lean
∃ X K e f o, ReturnsAt K e f o ∧ WholeComparison K ∧ Range.Unique K ∧ Release.Expands K K ∧
  History.Continues K e f o ∧ Positive.positive_return K e f ∧ Ordered.ordered_grows K e ∧
  Ordered.ordered_cycle K ∧ (∀ (i j : Nat), Temperature.Decays K e f i j ↔ j < i) ∧ (¬∃ S, (∃ x, S
  x) ∧ (∀ (x : X), S x → ¬Temperature.Vanishes K e f x) ∧ ∀ (x y : X), S x → (∀ (L : X → X → X →
  Prop), FullReply K L → L x x y) → S y) ∧ (∀ (x : X) (n : Nat), ∃ w, Temperature.Response K e f x
  (n + 2) 1 w) ∧ (∀ (n m : Nat) (w : X), ¬Temperature.Response K e f e (n + n + 1) (m + m) w) ∧
  ¬ScriptSign.script_sign_history K ∧ ¬VerifiedBit K (ScriptSign.script_sign_history K) ∧
  Joint.contact_least (Links K) K e f o ∧ ¬UnitCoverage (Links K) ∧ ¬Joint.contact_repeat (Links K)
```


## SignedDiagNative

### [`sd_native`](SignedDiagNative.lean#L43) · definition

```lean
{X : Type} → {Q : X → X → Prop} → {e f o : X} → OrbitPlane.Spine Q e f o → Bool →
  PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier
  Q e → PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e ×
  PolarCode.polar_code_carrier Q e → PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier
  Q e × PolarCode.polar_code_carrier Q e → PolarCode.polar_code_carrier Q e ×
  PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e → Prop
```

### [`sd_native_read`](SignedDiagNative.lean#L47) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} (p : OrbitPlane.Spine Q e f o) {x a y b :
  PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier Q e × PolarCode.polar_code_carrier
  Q e}, Joint.joint_read p s x a y b → Joint.sd_native p s x a y b
```

### [`sd_native_compare`](SignedDiagNative.lean#L53) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {s : Bool} (r : ReturnsAt K e f o) {x a y b :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e} {v : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e}, Joint.sd_native (ReturnsAt.spine r) s x a y b → (y =
  (PolarCode.polar_code_one (Links K) e, PolarCode.polar_code_zero (ReturnsAt.spine r),
  PolarCode.polar_code_zero (ReturnsAt.spine r)) ∨ ∃ w, y = (PolarCode.polar_code_zero
  (ReturnsAt.spine r), w)) → Ordered.ordered_eq3 b (Joint.joint_generator (ReturnsAt.spine r) s v y)
  → PolarCode.polar_code_eq (Joint.joint_positive (ReturnsAt.spine r) a y) (Joint.joint_positive
  (ReturnsAt.spine r) (Joint.joint_generator (ReturnsAt.spine r) s v x) y)
```

### [`sd_native_iff`](SignedDiagNative.lean#L81) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o) (s : Bool) {F :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e → PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e → Prop}, (∀ (x
  : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), ∃ a, F x a) → have z := PolarCode.polar_code_zero
  (ReturnsAt.spine r); Joint.joint_tests (ReturnsAt.spine r) s F ↔ (∀ (b :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), F (PolarCode.polar_code_one (Links K) e, z, z) b →
  PolarCode.polar_code_eq b.fst z) ∧ (∀ (y b : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e), F y b → y =
  (z, PolarCode.polar_code_one (Links K) e, z) ∨ y = (z, z, PolarCode.polar_code_one (Links K) e) →
  Ordered.ordered_eq2 b.snd (z, z)) ∧ ∀ (x a y b : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e), F x a → F y
  b → y = (PolarCode.polar_code_one (Links K) e, z, z) ∨ y = (z, PolarCode.polar_code_one (Links K)
  e, z) ∨ y = (z, z, PolarCode.polar_code_one (Links K) e) → Joint.sd_native (ReturnsAt.spine r) s x
  a y b
```


## SignedDiagNegative

### [`sd_negative_cancel`](SignedDiagNegative.lean#L32) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d z : X}, OrbitPlane.Spine Q e f o →
  OrbitPlane.Polar.Abelian Q e f → Concise.NativeIncidencePlane.Times Q e f a a b →
  Concise.NativeIncidencePlane.Times Q e f b a c → Concise.NativeIncidencePlane.Times Q e f c d e →
  Concise.NativeIncidencePlane.Times Q e f z z d → ∃ w, Concise.NativeIncidencePlane.Times Q e f w w
  a
```

### [`sd_negative_cell`](SignedDiagNegative.lean#L46) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a h : X}, OrbitPlane.Spine Q e f o → SquareValue Q e f h →
  Concise.NativeIncidencePlane.Plus Q e f h a e → ¬Concise.NativeIncidencePlane.Origin Q a → ∃ x b c
  d, Concise.NativeIncidencePlane.Radial Q e x ∧ Seed.Dual Q e false x x d ∧
  ¬Concise.NativeIncidencePlane.Origin Q d ∧ Concise.NativeIncidencePlane.Times Q e f a a b ∧
  Concise.NativeIncidencePlane.Times Q e f b a c ∧ Concise.NativeIncidencePlane.Times Q e f c d e
```

### [`sd_negative_axis`](SignedDiagNegative.lean#L63) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d x y : X}, OrbitPlane.Spine Q e f o → Seed.Dual Q e false x
  y d → Concise.NativeIncidencePlane.Radial Q e d
```

### [`sd_negative_history`](SignedDiagNegative.lean#L72) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → have Q := Links K;
  ScriptSign.script_sign_history K ↔ ∀ (x d : X), Concise.NativeIncidencePlane.Radial Q e x →
  Seed.Dual Q e false x x d → ¬Concise.NativeIncidencePlane.Origin Q d → ∃ D z, Dilation Q D ∧ D e z
  ∧ D z d
```


## SignedDiagPair

### [`sd_pair_dual`](SignedDiagPair.lean#L32) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → Seed.Agree L (Seed.Dual (Links K) e false)
```

### [`sd_pair_keep`](SignedDiagPair.lean#L39) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y u v : X} {L : X → X → X → Prop} {M N : X → X → Prop},
  OrbitPlane.Polar.Partners K L e f o → LinkedPair K M N → M x u → N y v → ∀ (d : X), L x y d ↔ L u
  v d
```

### [`sd_pair_column`](SignedDiagPair.lean#L49) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d x y : X}, ReturnsAt K e f o → Seed.Dual (Links K) e
  false x y d → ∃ t, Concise.NativeIncidencePlane.Radial (Links K) e t ∧ K t e d
```

### [`sd_pair_labels`](SignedDiagPair.lean#L70) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → (ScriptSign.script_sign_history K ↔ ∀ (x d : X), Concise.NativeIncidencePlane.Radial
  (Links K) e x → L x x d → ¬Concise.NativeIncidencePlane.Origin (Links K) d → ∃ M N z, LinkedPair K
  M N ∧ M e z ∧ M z d)
```

### [`sd_pair_unmarked`](SignedDiagPair.lean#L94) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop}, OrbitPlane.Polar.Partners K
  L e f o → (ScriptSign.script_sign_history K ↔ ∃ o' e', ConstantRow K o' e' ∧ ∀ (x d : X), L x x d
  → d = o' ∨ ∃ M N z u v, LinkedPair K M N ∧ M e' z ∧ M z d ∧ K u e' z ∧ K v e' d ∧ ∀ (i j a b t :
  X), M i a → N j b → (L i j t ↔ L a b t) ∧ (L j i t ↔ L b a t))
```


## SignedDiagRadius

### [`sd_radius_fixed`](SignedDiagRadius.lean#L31) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X}, OrbitPlane.Spine Q e f o → OrbitPlane.Polar.Abelian
  Q e f → SquareValue Q e f a → Concise.NativeIncidencePlane.Times Q e f x x a →
  OrbitPlane.Polar.Adjoint Q e f x x
```

### [`sd_radius_ratio`](SignedDiagRadius.lean#L45) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e →
  OrbitPlane.Polar.Abelian Q e f → (∀ (n d : X), SquareValue Q e f n →
  Concise.NativeIncidencePlane.Plus Q e f n d e → ∃ y, Concise.NativeIncidencePlane.Times Q e f y y
  d) → RootCell.FixedRoots Q e f
```

### [`sd_radius_cycle`](SignedDiagRadius.lean#L64) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (∀ (n d : X), SquareValue
  (Links K) e f n → Concise.NativeIncidencePlane.Plus (Links K) e f n d e → ∃ y,
  Concise.NativeIncidencePlane.Times (Links K) e f y y d) → Ordered.ordered_cycle K
```

### [`sd_radius_coverage`](SignedDiagRadius.lean#L83) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e →
  OrbitPlane.Polar.Abelian Q e f → (∀ (n d : X), SquareValue Q e f n →
  Concise.NativeIncidencePlane.Plus Q e f n d e → ∃ y, Concise.NativeIncidencePlane.Times Q e f y y
  d) → UnitCoverage Q
```

### [`sd_radius_history`](SignedDiagRadius.lean#L99) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (ScriptSign.script_sign_history
  K ↔ ∀ (n d : X), SquareValue (Links K) e f n → Concise.NativeIncidencePlane.Plus (Links K) e f n d
  e → ∃ y, Concise.NativeIncidencePlane.Times (Links K) e f y y d)
```


## SignedDiagRaw

### [`sd_probe_repeat`](SignedDiagRaw.lean#L35) · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [`sd_raw_pair`](SignedDiagRaw.lean#L42) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K
  e f o → Seed.Equivalent Q (Links K) → (LinkedPair K M N ↔ Covers M ∧ Covers N ∧ (∀ (D : X → X →
  Prop), ProbeSymmetry Q D → ∀ {x u v i j : X}, M x u → D x v → D u i → M v j →
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j) ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y
  ↔ Q u v))
```

### [`sd_raw_history`](SignedDiagRaw.lean#L64) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → (Joint.sd_probe_repeat Q e ↔ ScriptSign.script_sign_history K)
```

### [`sd_raw_iff`](SignedDiagRaw.lean#L90) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → (Joint.sd_probe_repeat Q e ↔
  Joint.contact_repeat Q)
```

### [`sd_raw_build`](SignedDiagRaw.lean#L96) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → Joint.sd_probe_repeat Q e → have A :=
  Seed.Dual Q e true; have B := Seed.Dual Q e false; OrbitPlane.Polar.Partners A B e f o ∧
  Seed.Equivalent Q (Links A) ∧ ReturnsAt A e f o ∧ ScriptSign.script_sign_history A ∧
  Joint.sd_reproduce A B ∧ Joint.contact_least Q A e f o ∧ ∀ (L : X → X → X → Prop),
  Joint.contact_least Q L e f o → Seed.Agree L A
```


## SignedDiagSelect

### [`sd_select_commute`](SignedDiagSelect.lean#L34) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {A : X → X → X → Prop} {M : X → X → Prop},
  DiagonalClosed (Links K) K e f o → ReturnsAt A e f o → Seed.Equivalent (Links K) (Links A) →
  Joint.sd_commutes K M → Joint.sd_commutes A M
```

### [`sd_select_square`](SignedDiagSelect.lean#L45) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d x : X} {A : X → X → X → Prop}, DiagonalClosed (Links K)
  K e f o → ReturnsAt A e f o → Seed.Equivalent (Links K) (Links A) → ∀ {L : X → X → X → Prop},
  Joint.sd_reproduce K L → L x x d → ¬Concise.NativeIncidencePlane.Origin (Links A) d → ∃ z,
  Concise.NativeIncidencePlane.Times (Links A) e f z z d
```

### [`sd_select_incidence`](SignedDiagSelect.lean#L56) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, DiagonalClosed (Links K) K e f o →
  Joint.sd_reproduce K (Seed.Dual (Links K) e false) → Joint.contact_repeat (Links K)
```

### [`sd_select_iff`](SignedDiagSelect.lean#L71) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o ∧ ScriptSign.script_sign_history
  K ↔ Joint.contact_least (Links K) K e f o ∧ Joint.sd_reproduce K (Seed.Dual (Links K) e false)
```

### [`sd_select_build`](SignedDiagSelect.lean#L81) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, DiagonalClosed (Links K) K e f o →
  Joint.sd_reproduce K (Seed.Dual (Links K) e false) → have Q := Links K; have A := Seed.Dual Q e
  true; OrbitPlane.Polar.Partners A (Seed.Dual Q e false) e f o ∧ Seed.Equivalent Q (Links A) ∧
  ReturnsAt A e f o ∧ ScriptSign.script_sign_history A ∧ Joint.contact_least Q A e f o ∧ ∀ (L : X →
  X → X → Prop), Joint.contact_least Q L e f o → Seed.Agree L A
```


## SignedDiagSigns

### [`sd_sign_pin`](SignedDiagSigns.lean#L41) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (p : OrbitPlane.Spine (Links K) e f o) {a b :
  PolarCode.polar_code_carrier (Links K) e} {i j : Bool}, ¬PolarCode.polar_code_eq a
  (PolarCode.polar_code_zero p) → PolarCode.polar_code_eq a (bif i then PolarCode.polar_code_neg p b
  else b) → PolarCode.polar_code_eq a (bif j then PolarCode.polar_code_neg p b else b) → i = j
```

### [`sd_sign_live`](SignedDiagSigns.lean#L52) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o) {v :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e},
  ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero (ReturnsAt.spine r), PolarCode.polar_code_zero
  (ReturnsAt.spine r)) → ∀ (s t : Bool), have p := ReturnsAt.spine r; have z :=
  PolarCode.polar_code_zero p; have G := Joint.joint_generator p s v; have H := bif t then
  Joint.joint_positive p else Joint.joint_negative p; ¬PolarCode.polar_code_eq (H (G (z, v))
  (PolarCode.polar_code_one (Links K) e, z, z)) z
```

### [`sd_sign_iff`](SignedDiagSigns.lean#L76) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o) {v :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e},
  ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero (ReturnsAt.spine r), PolarCode.polar_code_zero
  (ReturnsAt.spine r)) → ∀ (s t skew : Bool), have p := ReturnsAt.spine r; have G :=
  Joint.joint_generator p s v; have H := bif t then Joint.joint_positive p else Joint.joint_negative
  p; (∀ (x y : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), PolarCode.polar_code_eq (H (G x) y) (bif skew then
  PolarCode.polar_code_neg p (H x (G y)) else H x (G y))) ↔ skew = bif s then t else !t
```

### [`sd_sign_exists`](SignedDiagSigns.lean#L100) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (r : ReturnsAt K e f o), have p := ReturnsAt.spine
  r; ∃ v, ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero p, PolarCode.polar_code_zero p) ∧
  ¬Ordered.ordered_eq3 (Ordered.ordered_boost p v (PolarCode.polar_code_zero p, v))
  (Ordered.ordered_compact p v (PolarCode.polar_code_zero p, v)) ∧ ∀ (s t skew : Bool), have G :=
  Joint.joint_generator p s v; have H := bif t then Joint.joint_positive p else Joint.joint_negative
  p; (∀ (x y : PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), PolarCode.polar_code_eq (H (G x) y) (bif skew then
  PolarCode.polar_code_neg p (H x (G y)) else H x (G y))) ↔ skew = bif s then t else !t
```


## SignedDiagSkew

### [`sd_skew_cover`](SignedDiagSkew.lean#L33) · definition

```lean
{X : Type} → (X → X → X → Prop) → Prop
```

### [`sd_skew_outputs`](SignedDiagSkew.lean#L37) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → Joint.sd_skew_cover K → ∃ i j,
  Cycle.OrthogonalOutputs K i j
```

### [`sd_skew_fixed`](SignedDiagSkew.lean#L50) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → Joint.sd_skew_cover K →
  RootCell.FixedRoots (Links K) e f
```

### [`sd_skew_synthesis`](SignedDiagSkew.lean#L65) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → RootCell.FixedRoots (Links K) e
  f → (∃ i j, Cycle.OrthogonalOutputs K i j) → Joint.sd_skew_cover K
```

### [`sd_skew_growth`](SignedDiagSkew.lean#L81) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (Joint.sd_skew_cover K ↔ ∃ x,
  Ordered.ordered_grows K x)
```

### [`sd_skew_history`](SignedDiagSkew.lean#L87) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (ScriptSign.script_sign_history
  K ↔ Joint.sd_skew_cover K ∧ UnitCoverage (Links K))
```

### [`sd_skew_perpendicular`](SignedDiagSkew.lean#L96) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → have Q := Links K;
  ScriptSign.script_sign_history K ↔ ∃ l h, ConstantRow K l h ∧ ∀ (x y : X), ∃ a b i j c,
  Projective.pairing Q h x x a ∧ Projective.pairing Q h y y b ∧ Projective.pairing Q h i i c ∧
  HalfTurn Q i j ∧ (∀ (D : X → X → Prop), Corresponds D K K → Crosses K D → ∀ (z : X), D i z → j =
  z) ∧ (PerpendicularSum Q h a c b ∨ PerpendicularSum Q h b c a)
```


## SignedDiagSymmetry

### [`sd_symmetry_axis`](SignedDiagSymmetry.lean#L34) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X} {M : X → X → Prop}, ReturnsAt K e f o →
  Joint.sd_commutes K M → Concise.NativeIncidencePlane.Radial (Links K) e x → M x y →
  Concise.NativeIncidencePlane.Radial (Links K) e y
```

### [`sd_symmetry_line`](SignedDiagSymmetry.lean#L43) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M : X → X → Prop}, ReturnsAt K e f o → Covers M →
  Joint.sd_commutes K M → (∀ {x y : X}, M x y → (Concise.NativeIncidencePlane.Origin (Links K) x ↔
  Concise.NativeIncidencePlane.Origin (Links K) y)) → LineMotion (Links K) M
```

### [`sd_symmetry_iff`](SignedDiagSymmetry.lean#L70) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {M N : X → X → Prop}, ReturnsAt K e f o →
  (LinkedPair K M N ↔ Covers M ∧ Covers N ∧ Joint.sd_commutes K M ∧ ∀ {x y u v : X}, M x u → N y v →
  ∀ (d : X), K x y d ↔ K u v d)
```
