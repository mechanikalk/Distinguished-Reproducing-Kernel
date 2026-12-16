# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [growth-audit.json](growth-audit.json).

## RadialGrowthPolar

### [rg_detect](RadialGrowthPolar.lean#L77)

Theorem

```lean
theorem rg_detect (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) {S : X → Prop} (v : Range.Fixed K S) :
    (∃ z, S z ∧ Links K x z) ↔ S y
```

### [rg_hit](RadialGrowthPolar.lean#L51)

Theorem

```lean
theorem rg_hit (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) :
    ∃ z, Links K x z ∧ Range.Precedes K z y
```

### [rg_hull](RadialGrowthPolar.lean#L61)

Theorem

```lean
theorem rg_hull (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) (S : X → Prop) :
    (∃ z, Range.Hull K S z ∧ Links K x z) ↔ Range.Hull K S y
```

### [rg_minimal](RadialGrowthPolar.lean#L36)

Theorem

```lean
theorem rg_minimal (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) (hit : Links K x z) :
    Range.Precedes K y z
```

### [rg_neighbour](RadialGrowthPolar.lean#L71)

Theorem

```lean
theorem rg_neighbour (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    ∃ y, Links K x y
```

## RadialGrowthImage

### [rg_diagonal](RadialGrowthImage.lean#L64)

Theorem

```lean
theorem rg_diagonal (r : ReturnsAt K e f o) (kx : K x x a) :
    ∃ y b t, Projective.metric (Links K) e true o x b t ∧
      Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
      UnitInterior (Links K) y ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
      Dual (Links K) e false y y a
```

### [rg_image](RadialGrowthImage.lean#L36)

Theorem

```lean
theorem rg_image (r : ReturnsAt K e f o) (kx : K x x a)
    (met : Projective.metric (Links K) e true o x b t)
    (yy : Projective.pairing (Links K) e y y b) :
    UnitInterior (Links K) y ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
      Dual (Links K) e false y y a
```

## RadialGrowthInverse

### [rg_gap](RadialGrowthInverse.lean#L35)

Theorem

```lean
theorem rg_gap (r : ReturnsAt K e f o) (iy : UnitInterior (Links K) y)
    (yy : Projective.pairing (Links K) e y y b) :
    ∃ n t, SquareValue (Links K) e f n ∧
      ∀ x, Projective.pairing (Links K) e x x n →
        Projective.metric (Links K) e true o x b t
```

### [rg_inverse](RadialGrowthInverse.lean#L58)

Theorem

```lean
theorem rg_inverse (r : ReturnsAt K e f o) (iy : UnitInterior (Links K) y) :
    ∃ x b t, Projective.metric (Links K) e true o x b t ∧
      Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o
```

### [rg_same](RadialGrowthInverse.lean#L67)

Theorem

```lean
theorem rg_same (r : ReturnsAt K e f o)
    (met : Projective.metric (Links K) e true o x b t)
    (yy : Projective.pairing (Links K) e y y b) :
    K x x a ↔ Dual (Links K) e false y y a
```

## RadialGrowthView

### [rg_radial](RadialGrowthView.lean#L56)

Theorem

```lean
theorem rg_radial (h : ir_table K) :
    (∀ x, Range.Precedes K x x) ∧
    (∀ x y z, Range.Precedes K x y → Range.Precedes K y z → Range.Precedes K x z) ∧
    (∀ x a, K x x a → Range.Precedes K x a ∧ ¬ Range.Precedes K a x) ∧
    (∀ x, Origin (Links K) x ↔ ∀ y, Range.Precedes K x y) ∧
    (∀ x, ¬ Origin (Links K) x → ∃ y, Links K x y)
```

### [rg_view](RadialGrowthView.lean#L34)

Theorem

```lean
theorem rg_view (h : ir_table K) :
    ∃ (e o : X) (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      ConstantRow K o e ∧ Origin (Links K) o ∧
      (∀ x z, ConstantRow K x z → z=e) ∧
      Bridge (Links K) (Links L) G ∧ G e E ∧ G o O ∧ ir_carry G K L ∧
      DistinctAxis (Links K) e ∧ DistinctAxis (Links L) E ∧
      ReturnsAt L E F O ∧ script_sign_history L
```

## RadialGrowthBall

### [rg_ball](RadialGrowthBall.lean#L35)

Theorem

```lean
theorem rg_ball (r : ReturnsAt K e f o) :
    UnitInterior (Links K) y ↔ Range.Precedes K y e ∧ ¬ Range.Precedes K e y
```

### [rg_cross](RadialGrowthBall.lean#L56)

Theorem

```lean
theorem rg_cross (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ Origin (Links K) o ∧
      (∀ y a, rg_other K y a ↔ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
        Dual (Links K) e false y y a) ∧
      (∀ x a, K x x a → ∃ y b t, Projective.metric (Links K) e true o x b t ∧
        Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
        rg_other K y a) ∧
      ∀ y a, rg_other K y a → ∃ x b t, Projective.metric (Links K) e true o x b t ∧
        Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
        K x x a
```

### [rg_other](RadialGrowthBall.lean#L52)

Definition

```lean
def rg_other (K : X → X → X → Prop) (y a : X) :=
  ∃ e o, ConstantRow K o e ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
    Dual (Links K) e false y y a
```

## RadialGrowthContact

### [rg_contact](RadialGrowthContact.lean#L55)

Theorem

```lean
theorem rg_contact (h : ir_table K) (v : Range.Fixed K S) :
    (∀ x, S x → (∃ y, Links K x y) → ∃ y, S y ∧ Links K x y) ↔ ∀ x, S x
```

### [rg_contact_unique](RadialGrowthContact.lean#L75)

Theorem

```lean
theorem rg_contact_unique (h : ir_table K) :
    Range.Unique K ↔
      ∀ x, Range.Generated K x → (∃ y, Links K x y) → ∃ y, Range.Generated K y ∧ Links K x y
```

### [rg_fixed](RadialGrowthContact.lean#L36)

Theorem

```lean
theorem rg_fixed (h : ir_table K) :
    Range.Fixed K S ↔ (∃ x, S x) ∧ (∀ x y, S y → Range.Precedes K x y → S x) ∧
      ∀ x y z, S x → S y → K x y z → S z
```

### [rg_generated_fixed](RadialGrowthContact.lean#L49)

Theorem

```lean
theorem rg_generated_fixed (h : ir_table K) : Range.Fixed K (Range.Generated K)
```

## RadialGrowthOrigin

### [rg_constant](RadialGrowthOrigin.lean#L34)

Theorem

```lean
theorem rg_constant (h : ir_table K) (zero : Origin (Links K) x) :
    ∃ a, ConstantRow K x a
```

### [rg_send_edge](RadialGrowthOrigin.lean#L68)

Theorem

```lean
theorem rg_send_edge {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    {p : Y} (zero : Origin (Links K) (i p)) {u v : Y} (edge : Links L u v) :
    Links K (i u) (i v)
```

### [rg_send_zero](RadialGrowthOrigin.lean#L61)

Theorem

```lean
theorem rg_send_zero {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    {p : Y} (zero : Origin (Links K) (i p)) {u : Y} (z : Origin (Links L) u) :
    Origin (Links K) (i u)
```

### [rg_zero](RadialGrowthOrigin.lean#L46)

Theorem

```lean
theorem rg_zero (h : ir_table K) (ho : Origin (Links K) o)
    (xx : K x x a) (xo : K x o a) : Origin (Links K) x
```

## RadialGrowthState

### [rg_exact](RadialGrowthState.lean#L98)

Theorem

```lean
theorem rg_exact (h : ir_table K) :
    Range.Fixed K S ∧ ir_table (rg_part K S) ↔ ∀ x, S x
```

### [rg_only](RadialGrowthState.lean#L108)

Theorem

```lean
theorem rg_only (h : ir_table K) :
    (Range.Fixed K (fun _ => True) ∧ ir_table (rg_part K (fun _ => True))) ∧
    ∀ S T, Range.Fixed K S → ir_table (rg_part K S) →
      Range.Fixed K T → ir_table (rg_part K T) → ∀ x, S x ↔ T x
```

### [rg_onto](RadialGrowthState.lean#L39)

Theorem

```lean
theorem rg_onto {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    (v : Range.Fixed K S) (im : ∀ x, S x ↔ ∃ y, i y=x) :
    ∀ x, S x
```

### [rg_part](RadialGrowthState.lean#L55)

Definition

```lean
def rg_part (K : X → X → X → Prop) (S : X → Prop) (x y z : Subtype S) :=
  K x.val y.val z.val
```

### [rg_reentry](RadialGrowthState.lean#L104)

Theorem

```lean
theorem rg_reentry (h : ir_table K) :
    Range.Unique K ↔ ir_table (rg_part K (Range.Generated K))
```

### [rg_restrict](RadialGrowthState.lean#L58)

Theorem

```lean
theorem rg_restrict (h : ir_table K) (v : Range.Fixed K S)
    (law : ir_table (rg_part K S)) : ∀ x, S x
```

### [rg_whole](RadialGrowthState.lean#L64)

Theorem

```lean
theorem rg_whole (h : ir_table K) (full : ∀ x, S x) : ir_table (rg_part K S)
```

## RadialGrowthJoint

### [rg_labels](RadialGrowthJoint.lean#L37)

Theorem

```lean
theorem rg_labels (h : ir_table K) (a : X) :
    (∃ x, K x x a) ↔ ∃ y, rg_other K y a
```

### [rg_populated](RadialGrowthJoint.lean#L96)

Theorem

```lean
theorem rg_populated (h : ir_table K) :
    (∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x) ↔ ∀ x, S x
```

### [rg_reach](RadialGrowthJoint.lean#L72)

Theorem

```lean
theorem rg_reach (h : ir_table K) (x : X) :
    rg_update K S x ↔ ∃ z, S z
```

### [rg_solutions](RadialGrowthJoint.lean#L89)

Theorem

```lean
theorem rg_solutions (h : ir_table K) :
    (∀ x, S x ↔ rg_update K S x) ↔ (∀ x y, S x → S y)
```

### [rg_start](RadialGrowthJoint.lean#L54)

Theorem

```lean
theorem rg_start (h : ir_table K) (ka : K x x a) (m : rg_other K y b) :
    Range.Precedes K y a
```

### [rg_total](RadialGrowthJoint.lean#L48)

Theorem

```lean
theorem rg_total (h : ir_table K) (x y : X) : ∃ a, K x y a
```

### [rg_update](RadialGrowthJoint.lean#L68)

Definition

```lean
def rg_update (K : X → X → X → Prop) (S : X → Prop) (x : X) :=
  let T := Range.Hull K (Growth.Step K S)
  Range.Hull K (fun z => T z ∨ ∃ y, T y ∧ rg_other K y z) x
```

## RadialGrowthClosed

### [rg_closed](RadialGrowthClosed.lean#L68)

Theorem

```lean
theorem rg_closed (h : ir_table K) (v : Range.Fixed K S) :
    (∀ y a, S y → rg_other K y a → S a) ↔ ∀ x, S x
```

### [rg_dual_unique](RadialGrowthClosed.lean#L85)

Theorem

```lean
theorem rg_dual_unique (h : ir_table K) :
    Range.Unique K ↔ ∀ y a, Range.Generated K y → rg_other K y a → Range.Generated K a
```

### [rg_equiv](RadialGrowthClosed.lean#L80)

Theorem

```lean
theorem rg_equiv (h : ir_table K) :
    ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x)) ↔
      Range.Fixed K S ∧ ir_table (rg_part K S)
```

### [rg_exhaust](RadialGrowthClosed.lean#L44)

Theorem

```lean
theorem rg_exhaust {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    (down : ∀ x y, Range.Precedes K x (i y) → ∃ z, i z=x) :
    ∀ x, ∃ z, i z=x
```

### [rg_single](RadialGrowthClosed.lean#L37)

Theorem

```lean
theorem rg_single (h : ir_table K) (v : K x y a) (w : K x y b) : a=b
```

### [rg_substate](RadialGrowthClosed.lean#L60)

Theorem

```lean
theorem rg_substate (h : ir_table K) :
    (∀ x y, S y → Range.Precedes K x y → S x) ∧ ir_table (rg_part K S) ↔ ∀ x, S x
```

## RadialGrowthRecord

### [rg_compact_record](RadialGrowthRecord.lean#L63)

Theorem

```lean
theorem rg_compact_record (h : ir_table K) (v : Range.Fixed K S) (n : Nat) (P : Prop) :
    fold_record (rg_part K S) n P ↔ P
```

### [rg_fold_back](RadialGrowthRecord.lean#L85)

Theorem

```lean
theorem rg_fold_back (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) (n : Nat) :
    let L := rg_part K S
    (∃ P : Prop, fold_record L 1 P) ↔
      fold_record L (n+1) (ir_table L ∧ (∀ m : Nat, ∀ P : Prop, fold_record L m P ↔ P) ∧
        (∀ x, S x ↔ rg_update K S x) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record L (m+1) P ↔ (∀ x, S x) ∧ P))
```

### [rg_inhabited](RadialGrowthRecord.lean#L55)

Theorem

```lean
theorem rg_inhabited (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) :
    (∃ P : Prop, fold_record (rg_part K S) 1 P) ↔ ∀ x, S x
```

### [rg_internal](RadialGrowthRecord.lean#L81)

Theorem

```lean
theorem rg_internal (h : ir_table K) (v : Range.Fixed K S) (n : Nat) :
    fold_record (rg_part K S) n (ir_table (rg_part K S)) ↔ ∀ x, S x
```

### [rg_record](RadialGrowthRecord.lean#L46)

Theorem

```lean
theorem rg_record (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) (n : Nat) (P : Prop) :
    fold_record (rg_part K S) (n+1) P ↔ (∀ x, S x) ∧ P
```

### [rg_written](RadialGrowthRecord.lean#L38)

Theorem

```lean
theorem rg_written (n : Nat) (P : Prop) (w : fold_record (rg_part K S) (n+1) P) :
    (∃ x, S x) ∧ P
```

## RadialGrowthHeatScale

### [rg_decay_of_unique](RadialGrowthHeatScale.lean#L43)

Theorem

```lean
theorem rg_decay_of_unique (law : ReturnsAt K e f o) (uniq : Range.Unique K) (lt : t' < n) :
    rg_decays K e f n t'
```

### [rg_decays](RadialGrowthHeatScale.lean#L38)

Definition

```lean
def rg_decays (K : X → X → X → Prop) (e f : X) (a b : Nat) :=
  ∀ m, SquareValue (Links K) e f m → ∃ n : Nat, ∀ i, n ≤ i → ∀ x, Front K i x →
    ∀ d g z v u, Shell K e f x d g → Times (Links K) e f m g z →
      Power (Links K) e f z b v → Power (Links K) e f d a u → NormLess (Links K) e v u
```

### [rg_marked_front](RadialGrowthHeatScale.lean#L64)

Theorem

```lean
theorem rg_marked_front (law : ReturnsAt K e f o) (n : Nat) :
    ∃ x d, Front K n x ∧ K x x d ∧ Projective.Mark (Links K) e d
```

### [rg_sharp](RadialGrowthHeatScale.lean#L125)

Theorem

```lean
theorem rg_sharp (law : ReturnsAt K e f o) (pos : 1 ≤ t') :
    rg_decays K e f n t' ↔ Range.Unique K ∧ t' < n
```

### [rg_shell_scale](RadialGrowthHeatScale.lean#L82)

Theorem

```lean
theorem rg_shell_scale (law : ReturnsAt K e f o) (sm : SquareValue (Links K) e f m)
    (mm : Plus (Links K) e f m m r) (out : K a a x) (sg : Shell K e f x d g)
    (rg : Times (Links K) e f r g z) : NormBelow (Links K) e f m z
```

### [rg_unique_of_decay](RadialGrowthHeatScale.lean#L96)

Theorem

```lean
theorem rg_unique_of_decay (law : ReturnsAt K e f o) (pos : 1 ≤ t')
    (test : rg_decays K e f n t') : Range.Unique K
```

## RadialGrowthHeatUnit

### [rg_cool_one](RadialGrowthHeatUnit.lean#L36)

Theorem

```lean
theorem rg_cool_one (law : ReturnsAt K e f o) (row : K x x m) :
    Range.Generated K x ↔ ∃ (n : Nat) (w z : X), Weight K e f e n w ∧
      Times (Links K) e f m w z ∧ NormBelow (Links K) e f z e
```

### [rg_cooling](RadialGrowthHeatUnit.lean#L121)

Theorem

```lean
theorem rg_cooling (h : ir_table K) :
    ∃ e, (∃ o, ConstantRow K o e) ∧
      (∀ x, rg_cools K e x ↔ Range.Generated K x) ∧
      (Range.Unique K ↔ ∀ x, rg_cools K e x)
```

### [rg_cools](RadialGrowthHeatUnit.lean#L61)

Definition

```lean
def rg_cools (K : X → X → X → Prop) (e x : X) :=
  let Q := Links K
  ∃ m d j v w z, K x x m ∧ K e e d ∧ Projective.exponent Q e d j v ∧
    Projective.inverse Q e v w ∧ Projective.times Q e m w z ∧ NormTest Q e z e
```

### [rg_cools_chart](RadialGrowthHeatUnit.lean#L89)

Theorem

```lean
theorem rg_cools_chart (law : ReturnsAt K e f o) (x : X) :
    rg_cools K e x ↔ Range.Generated K x
```

### [rg_cools_map](RadialGrowthHeatUnit.lean#L105)

Theorem

```lean
theorem rg_cools_map {Y : Type} {G : X → Y → Prop} {L : Y → Y → Y → Prop} {E U : Y}
    (p : DistinctAxis (Links K) e) (s : DistinctAxis (Links L) E)
    (d : Bridge (Links K) (Links L) G) (k : ir_carry G K L)
    (de : G e E) (dx : G x U) :
    rg_cools K e x ↔ rg_cools L E U
```

### [rg_indices](RadialGrowthHeatUnit.lean#L66)

Theorem

```lean
theorem rg_indices (p : Spine Q e f o) :
    (∃ j, Projective.exponent Q e d j v) ↔ ∃ n, Power Q e f d n v
```

### [rg_thermal](RadialGrowthHeatUnit.lean#L147)

Theorem

```lean
theorem rg_thermal (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (∀ a b : Nat, 1 ≤ b → (rg_decays A E F a b ↔ Range.Unique K ∧ b<a)) ∧
      (rg_decays A E F 2 1 ↔ Range.Unique K)
```

## RadialGrowthSteps

### [rg_first](RadialGrowthSteps.lean#L37)

Theorem

```lean
theorem rg_first (h : ir_table K) (k : K x x a) :
    ∃ y, Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a
```

### [rg_joint](RadialGrowthSteps.lean#L76)

Theorem

```lean
theorem rg_joint (h : ir_table K) :
    let S := Range.Generated K
    (Range.Unique K ↔ ir_table (rg_part K S)) ∧
    (ir_table (rg_part K S) ↔ ∀ x, S x → (∃ y, Links K x y) → ∃ y, S y ∧ Links K x y) ∧
    (ir_table (rg_part K S) ↔ ∀ y a, S y → rg_other K y a → S a) ∧
    (ir_table (rg_part K S) ↔ ∀ x, S x ↔ rg_update K S x) ∧
    (∃ e, (∃ o, ConstantRow K o e) ∧ (ir_table (rg_part K S) ↔ ∀ x, rg_cools K e x)) ∧
    ∀ n, ir_table (rg_part K S) ↔ fold_record (rg_part K S) n (ir_table (rg_part K S))
```

### [rg_steps](RadialGrowthSteps.lean#L46)

Theorem

```lean
theorem rg_steps (h : ir_table K) (n : Nat) :
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    ∃ x y a, S x ∧ Growth.Seen K T x x a ∧ ¬ Range.Hull K S a ∧
      Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a
```

### [rg_thermal_return](RadialGrowthSteps.lean#L64)

Theorem

```lean
theorem rg_thermal_return (h : ir_table K) :
    let B := rg_part K (Range.Generated K)
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (∀ a b : Nat, 1 ≤ b → (rg_decays A E F a b ↔ ir_table B ∧ b<a)) ∧
      (rg_decays A E F 2 1 ↔ ir_table B)
```

### [rg_unfinished](RadialGrowthSteps.lean#L58)

Theorem

```lean
theorem rg_unfinished (h : ir_table K) (n : Nat) :
    let T := Range.Hull K (Growth.Stage K (n+1))
    ∃ y a, T y ∧ rg_other K y a ∧ ¬ T a
```

## RadialGrowthEntry

### [rg_binary](RadialGrowthEntry.lean#L71)

Theorem

```lean
theorem rg_binary (n : Nat) :
    ir_datum Q ↔ ∃ e o,
      let A := Dual Q e true
      let P := fold_record A (n+1)
      P (ir_base Q e o) ∧ P (sc_cycle Q e o) ∧
      P (Equivalent Q (Links A)) ∧ P (Agree (Seed.Rebuild A) A) ∧
      P (∀ S, (∀ x y, S y → Range.Precedes A x y → S x) ∧ ir_table (rg_part A S) ↔ ∀ x, S x) ∧
      P (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update A S x)) ↔ ∀ x, S x) ∧
      P (∀ S, (∀ x, S x ↔ rg_update A S x) →
        ((∃ B : Prop, fold_record (rg_part A S) 1 B) ↔ ∀ x, S x)) ∧
      P (∀ m : Nat, ∀ B : Prop, fold_record A m B ↔ B)
```

### [rg_example](RadialGrowthEntry.lean#L92)

Theorem

```lean
theorem rg_example :
    ∃ (X : Type) (K : X → X → X → Prop),
      ir_table K ∧ Range.Unique K ∧
      ir_table (rg_part K (Range.Generated K)) ∧
      (∀ n, ∃ x y a, Growth.Stage K n x ∧ Growth.Seen K (Growth.Stage K (n+1)) x x a ∧
        ¬ Range.Hull K (Growth.Stage K n) a ∧ Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a) ∧
      (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x)) ↔ ∀ x, S x) ∧
      ∀ n, fold_record K n (ir_table K ∧ Range.Unique K ∧
        ∀ T, Range.Fixed K T ∧ ir_table (rg_part K T) ↔ ∀ x, T x)
```

### [rg_outcome](RadialGrowthEntry.lean#L36)

Theorem

```lean
theorem rg_outcome (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ir_table A ∧ Equivalent Q (Links A) ∧ Agree (Seed.Rebuild A) A ∧
    (∀ a, (∃ x, A x x a) ↔ ∃ y, rg_other A y a) ∧
    (∀ n : Nat, ∃ y a, Range.Hull A (Growth.Stage A (n+1)) y ∧ rg_other A y a ∧
      ¬ Range.Hull A (Growth.Stage A (n+1)) a) ∧
    (∀ S, (∀ x y, S y → Range.Precedes A x y → S x) ∧ ir_table (rg_part A S) ↔ ∀ x, S x) ∧
    (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update A S x)) ↔ ∀ x, S x) ∧
    (∀ S, (∀ x, S x ↔ rg_update A S x) →
      ((∃ P : Prop, fold_record (rg_part A S) 1 P) ↔ ∀ x, S x)) ∧
    (Range.Unique A ↔ ir_table (rg_part A (Range.Generated A)))
```

### [rg_solution](RadialGrowthEntry.lean#L53)

Theorem

```lean
theorem rg_solution (h : ir_table K) (S : X → Prop) (n : Nat) :
    let L := rg_part K S
    (Range.Fixed K S ∧ ir_table L) ↔
      (∀ x, S x ↔ rg_update K S x) ∧
      fold_record L (n+1) (ir_table L ∧ ir_table K ∧
        (∀ T, ((∃ x, T x) ∧ (∀ x, T x ↔ rg_update K T x)) ↔ ∀ x, T x) ∧
        (∀ T, Range.Fixed K T ∧ ir_table (rg_part K T) ↔ ∀ x, T x) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record L m P ↔ P))
```
