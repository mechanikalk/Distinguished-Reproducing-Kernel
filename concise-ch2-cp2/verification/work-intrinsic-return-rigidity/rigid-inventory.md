# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [rigid-audit.json](rigid-audit.json).

## ReturnRigidEqual

### [rr_equal](ReturnRigidEqual.lean#L36)

Theorem

```lean
theorem rr_equal (h : rb_constraints Q e o) (eq : e=o) : ∀ x y, Q x y
```

### [rr_full](ReturnRigidEqual.lean#L63)

Theorem

```lean
theorem rr_full (h : ∀ x y, Q x y) (e : X) : rb_constraints Q e e
```

## ReturnRigidAxis

### [rr_axis](ReturnRigidAxis.lean#L36)

Theorem

```lean
theorem rr_axis (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    (¬ ∃ t, Q e t ∧ Q o t) ∧ (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    ∀ x, Aligned Q e x → x=e ∨ x=o
```

### [rr_pin](ReturnRigidAxis.lean#L73)

Theorem

```lean
theorem rr_pin (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (r : Radial Q e x) (row : SameRow Q x y) : y=x
```

### [rr_quiet](ReturnRigidAxis.lean#L67)

Theorem

```lean
theorem rr_quiet (d : Bridge Q Q D) (xu : D x u) (yv : D y v) (q : sx_quiet Q x y) :
    sx_quiet Q u v
```

### [rr_turn](ReturnRigidAxis.lean#L61)

Theorem

```lean
theorem rr_turn (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (x : X) :
    ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a
```

## ReturnRigidWalk

### [rr_away](ReturnRigidWalk.lean#L81)

Theorem

```lean
theorem rr_away (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (quiet : sx_quiet Q e x) :
    ∃ D, Bridge Q Q D ∧ D x o ∧ ∃ u, D u e ∧ (Q u e ∨ Q u o)
```

### [rr_compose](ReturnRigidWalk.lean#L65)

Theorem

```lean
theorem rr_compose (d : Bridge Q Q D) (m : Bridge Q Q M) :
    Bridge Q Q (fun a b => ∃ c, D a c ∧ M c b)
```

### [rr_layer](ReturnRigidWalk.lean#L36)

Theorem

```lean
theorem rr_layer (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ S, sx_layer Q e S ∧ S e ∧ ∀ x, S x → x=e ∨ x=o
```

### [rr_orbit](ReturnRigidWalk.lean#L106)

Theorem

```lean
theorem rr_orbit (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (xx : Q x x) :
    ∃ D, Bridge Q Q D ∧ D e x
```

### [rr_start](ReturnRigidWalk.lean#L44)

Theorem

```lean
theorem rr_start (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ D f, Bridge Q Q D ∧ D e f ∧ sx_quiet Q e f
```

### [rr_swap](ReturnRigidWalk.lean#L100)

Theorem

```lean
theorem rr_swap (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (oo : Q o o) :
    ∃ D, Bridge Q Q D ∧ D e o
```

## ReturnRigidLast

### [rr_last](ReturnRigidLast.lean#L36)

Theorem

```lean
theorem rr_last (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ y, Q y y ∧ ∀ x, sx_quiet Q y x → x=e ∨ x=o
```

### [rr_quiet_pair](ReturnRigidLast.lean#L63)

Theorem

```lean
theorem rr_quiet_pair (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) :
    ∃ f, Q f f ∧ sx_quiet Q e f ∧ ∀ z, sx_quiet Q e z → SameRow Q f z ∨ z=o
```

### [rr_row_copy](ReturnRigidLast.lean#L56)

Theorem

```lean
theorem rr_row_copy (d : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (r : SameRow Q x y) : SameRow Q u v
```

## ReturnRigidShift

### [rr_three](ReturnRigidShift.lean#L67)

Theorem

```lean
theorem rr_three (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) (xx : Q x x) (ax : Q a x) (bx : Q b x) (cx : Q c x) :
    SameRow Q a b ∨ SameRow Q a c ∨ SameRow Q b c
```

### [rr_two](ReturnRigidShift.lean#L36)

Theorem

```lean
theorem rr_two (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) :
    ∃ f t, Q f f ∧ ¬ Q f e ∧ Q t e ∧ Q t f ∧
      ∀ z, Q z e → SameRow Q t z ∨ z=e
```

## ReturnRigidMixed

### [rr_mixed](ReturnRigidMixed.lean#L37)

Theorem

```lean
theorem rr_mixed (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) : False
```

## ReturnRigidInterchange

### [rr_exchange](ReturnRigidInterchange.lean#L35)

Theorem

```lean
theorem rr_exchange (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (d : Bridge Q Q D) (eo : D e o) : D o e
```

### [rr_exclusive](ReturnRigidInterchange.lean#L58)

Theorem

```lean
theorem rr_exclusive (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (qe : sx_quiet Q y e) (qo : sx_quiet Q y o) : False
```

### [rr_loops](ReturnRigidInterchange.lean#L47)

Theorem

```lean
theorem rr_loops (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (x : X) : Q x x
```

## ReturnRigidUniform

### [rr_quiet_row](ReturnRigidUniform.lean#L62)

Theorem

```lean
theorem rr_quiet_row (sym : ∀ x y, Q x y → Q y x) (r : SameRow Q x y)
    (q : sx_quiet Q x t) : sx_quiet Q y t
```

### [rr_single](ReturnRigidUniform.lean#L37)

Theorem

```lean
theorem rr_single (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (xa : sx_quiet Q x a) (xb : sx_quiet Q x b) :
    SameRow Q a b
```

### [rr_uniform](ReturnRigidUniform.lean#L72)

Theorem

```lean
theorem rr_uniform (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) : False
```

## ReturnRigidOrigin

### [rr_marked](ReturnRigidOrigin.lean#L56)

Theorem

```lean
theorem rr_marked :
    rb_constraints Q e o ∧ e≠o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [rr_moves](ReturnRigidOrigin.lean#L43)

Theorem

```lean
theorem rr_moves (h : rb_constraints Q e o) (neq : e≠o) : ¬ ∀ x, rb_still Q x
```

### [rr_origin](ReturnRigidOrigin.lean#L46)

Theorem

```lean
theorem rr_origin (h : rb_constraints Q e o) (neq : e≠o) :
    Origin Q o ∧ ∀ x, rb_still Q x ↔ x=o
```

### [rr_previous](ReturnRigidOrigin.lean#L50)

Theorem

```lean
theorem rr_previous (h : rb_constraints Q e o) (neq : e≠o) :
    ir_base Q e o ∧ sc_cycle Q e o
```

### [rr_reference](ReturnRigidOrigin.lean#L37)

Theorem

```lean
theorem rr_reference (h : rb_constraints Q e o) (neq : e≠o) : ¬ rb_still Q e
```

## ReturnRigidSplit

### [rr_classify](ReturnRigidSplit.lean#L93)

Theorem

```lean
theorem rr_classify : (∃ e o, rb_constraints Q e o) ↔
    ((∃ _e : X, ∀ x y, Q x y) ∨ ir_datum Q)
```

### [rr_datum](ReturnRigidSplit.lean#L37)

Definition

```lean
def rr_datum (Q : X → X → Prop) :=
  (¬ ∀ x y, Q x y) ∧ ∃ e o, rb_constraints Q e o
```

### [rr_decide](ReturnRigidSplit.lean#L42)

Theorem

```lean
theorem rr_decide (h : rb_constraints Q e o) : e=o ∨ e≠o
```

### [rr_distinct](ReturnRigidSplit.lean#L61)

Theorem

```lean
theorem rr_distinct (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔ e≠o
```

### [rr_equiv](ReturnRigidSplit.lean#L85)

Theorem

```lean
theorem rr_equiv : rr_datum Q ↔ ir_datum Q
```

### [rr_split](ReturnRigidSplit.lean#L51)

Theorem

```lean
theorem rr_split (h : rb_constraints Q e o) :
    (e=o ∧ (∀ x y, Q x y) ∧ ∀ x, rb_still Q x) ∨
    (e≠o ∧ Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
      ir_base Q e o ∧ sc_cycle Q e o)
```

### [rr_tests](ReturnRigidSplit.lean#L68)

Theorem

```lean
theorem rr_tests (h : rb_constraints Q e o) :
    ((¬ ∀ x y, Q x y) ↔ ∃ x y, ¬ Q x y) ∧
    ((¬ ∀ x y, Q x y) ↔ ∃ x, ¬ Q x x) ∧
    ((¬ ∀ x y, Q x y) ↔ ∀ x, ¬ Q x x) ∧
    ((¬ ∀ x y, Q x y) ↔ ¬ ∀ x, rb_still Q x) ∧
    ((¬ ∀ x y, Q x y) ↔ Origin Q o)
```

## ReturnRigidRadial

### [rr_contact](ReturnRigidRadial.lean#L36)

Theorem

```lean
theorem rr_contact (h : rb_constraints Q e o) (neq : e≠o)
    (rx : Radial Q e x) (ry : Radial Q e y) (xt : Q x t) (yt : Q y t) : x=y
```

### [rr_new](ReturnRigidRadial.lean#L62)

Theorem

```lean
theorem rr_new (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    ∃ m z t, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z ∧
      Q z t ∧ ∀ x, S x → ¬ Q x t
```

### [rr_stage_axis](ReturnRigidRadial.lean#L46)

Theorem

```lean
theorem rr_stage_axis (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat)
    (hx : Growth.Stage (Dual Q e true) n x) : Radial Q e x
```

## ReturnRigidTrace

### [rr_advance](ReturnRigidTrace.lean#L57)

Theorem

```lean
theorem rr_advance (k : ir_table K) (n : Nat) (xx : K x x y)
    (top : ∀ a, Growth.Stage K n a → Range.Precedes K a x) :
    ∀ b, Growth.Stage K (n+1) b → Range.Precedes K b y
```

### [rr_max](ReturnRigidTrace.lean#L73)

Theorem

```lean
theorem rr_max (k : ir_table K) (z : Origin (Links K) o) (n : Nat)
    (hx : rr_trace K o n x) :
    Growth.Stage K n x ∧ ∀ a, Growth.Stage K n a → Range.Precedes K a x
```

### [rr_outside](ReturnRigidTrace.lean#L86)

Theorem

```lean
theorem rr_outside (k : ir_table K) (z : Origin (Links K) o) (n : Nat)
    (hx : rr_trace K o (n+1) x) : ¬ Range.Hull K (Growth.Stage K n) x
```

### [rr_trace](ReturnRigidTrace.lean#L36)

Definition

```lean
def rr_trace (K : X → X → X → Prop) (o : X) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => x=o)
    (fun _ S y => ∃ x, S x ∧ K x x y)
```

### [rr_value](ReturnRigidTrace.lean#L40)

Theorem

```lean
theorem rr_value (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat) :
    let T := rr_trace (Dual Q e true) o n
    ∃ x, T x ∧ ∀ y, T y → y=x
```

## ReturnRigidIndex

### [rr_index](ReturnRigidIndex.lean#L61)

Theorem

```lean
theorem rr_index (h : rb_constraints Q e o) (neq : e≠o) {m n : Nat}
    (hx : rr_trace (Dual Q e true) o m x)
    (hy : rr_trace (Dual Q e true) o n y) (yt : Q y t) :
    Q x t ↔ m=n
```

### [rr_injective](ReturnRigidIndex.lean#L40)

Theorem

```lean
theorem rr_injective (k : ir_table K) (z : Origin (Links K) o) {m n : Nat}
    (hx : rr_trace K o m x) (hy : rr_trace K o n x) : m=n
```

### [rr_probe](ReturnRigidIndex.lean#L79)

Theorem

```lean
theorem rr_probe (h : rb_constraints Q e o) (neq : e≠o) (n : Nat)
    (hx : rr_trace (Dual Q e true) o (n+1) x) :
    ∃ t, Q x t ∧ ∀ a, Growth.Stage (Dual Q e true) n a → ¬ Q a t
```

### [rr_stage_le](ReturnRigidIndex.lean#L34)

Theorem

```lean
theorem rr_stage_le {n m : Nat} (le : n ≤ m) (s : Growth.Stage K n x) :
    Growth.Stage K m x
```

### [rr_support](ReturnRigidIndex.lean#L55)

Theorem

```lean
theorem rr_support (g : ir_base Q e o) (c : sc_cycle Q e o) :
    Origin (Links (Dual Q e true)) o
```

## ReturnRigidGrowth

### [rr_extension](ReturnRigidGrowth.lean#L62)

Theorem

```lean
theorem rr_extension (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔
    ∃ S : Nat → X → Prop, S 0 o ∧ ∀ n,
      (∀ x, S n x → S (n+1) x) ∧
      ∃ y t, S (n+1) y ∧ Q y t ∧ ∀ x, S n x → ¬ Q x t
```

### [rr_growth](ReturnRigidGrowth.lean#L36)

Theorem

```lean
theorem rr_growth (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K
    (∀ m, m ≤ n → ∀ x y z, Growth.Seen K (S m) x y z → Growth.Seen K (S (n+1)) x y z) ∧
    (∀ x y z, S n x → S n y → S n z →
      (Growth.Seen K (S (n+1)) x y z ↔ Growth.Seen K (S n) x y z)) ∧
    ∃ x y t, rr_trace K o n x ∧ rr_trace K o (n+1) y ∧ S n x ∧
      Growth.Seen K (S (n+1)) x x y ∧ ¬ Range.Hull K (S n) y ∧
      Q y t ∧ (∀ a, S n a → ¬ Q a t) ∧
      (∀ m z, rr_trace K o m z → (Q z t ↔ m=n+1))
```

### [rr_matching](ReturnRigidGrowth.lean#L81)

Theorem

```lean
theorem rr_matching (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔
    ∃ A B : Nat → X → Prop,
      (∀ n, ∃ x t, A n x ∧ B n t) ∧
      (∀ n x y, A n x → A n y → x=y) ∧
      ∀ n m x t, A n x → B m t → (Q x t ↔ n=m)
```

## ReturnRigidRebuild

### [rr_binary](ReturnRigidRebuild.lean#L34)

Theorem

```lean
theorem rr_binary :
    rr_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [rr_history](ReturnRigidRebuild.lean#L83)

Theorem

```lean
theorem rr_history (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    (∀ x y z, Growth.Seen A (Growth.Stage A n) x y z ↔
      Growth.Seen B (Growth.Stage B n) x y z) ∧
    ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
      Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
      (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
      (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1))
```

### [rr_readback](ReturnRigidRebuild.lean#L64)

Theorem

```lean
theorem rr_readback (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) (x : X) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    (rr_trace A o n x ↔ rr_trace B o n x) ∧
    (Growth.Stage A n x ↔ Growth.Stage B n x)
```

### [rr_strict](ReturnRigidRebuild.lean#L53)

Theorem

```lean
theorem rr_strict :
    rr_datum Q ↔ ∃ e o, rb_constraints Q e o ∧
      ∃ S : Nat → X → Prop, S 0 o ∧ ∀ n,
        (∀ x, S n x → S (n+1) x) ∧
        ∃ y t, S (n+1) y ∧ Q y t ∧ ∀ x, S n x → ¬ Q x t
```

### [rr_unique](ReturnRigidRebuild.lean#L40)

Theorem

```lean
theorem rr_unique (h : rb_constraints Q e o) (gap : ¬ Q a b) :
    Origin Q o ∧ (∀ y, Origin Q y ↔ y=o) ∧
    ∀ v w, rb_constraints Q v w → w=o
```

## ReturnRigidEntry

### [rr_actions](ReturnRigidEntry.lean#L36)

Theorem

```lean
theorem rr_actions (h : rb_constraints Q e o) (gap : ¬ Q a b) :
    let B := dc_rebuild Q e
    ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let Z := polar_code_zero p
      Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
      (∃ d, ordered_products p d) ∧
      (¬ ∀ i j, Projective.star (Links L) E i j → i=j) ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (∃ v, (¬ ordered_eq2 v (Z,Z)) ∧
        ¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ v, ¬ ordered_eq2 v (Z,Z) → ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        (∀ x y, polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y)))) ↔
          skew = cond s t (!t)
```

### [rr_example](ReturnRigidEntry.lean#L74)

Theorem

```lean
theorem rr_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let B := dc_rebuild Q e
      rr_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧ e≠o ∧
      (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ ir_table B ∧
      (∀ n, fold_record B n (rr_datum Q ∧ Origin Q o ∧ ir_table B)) ∧
      ∀ n, ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
        Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
        (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
        (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1))
```

### [rr_fold](ReturnRigidEntry.lean#L59)

Theorem

```lean
theorem rr_fold (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let B := dc_rebuild Q e
    fold_record B n (rr_datum Q ∧ rb_constraints Q e o ∧ e≠o ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      dc_two Q e o ∧ Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (rr_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      ((¬ ∀ x y, Q x y) ↔ ∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧ ∃ y t, S (i+1) y ∧ Q y t ∧ ∀ x, S i x → ¬ Q x t) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P))
```
