# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [shift-audit.json](shift-audit.json).

## ReturnShiftTest

### [sh_keep](ReturnShiftTest.lean#L38)

Definition

```lean
def sh_keep (Q : X → X → Prop) (x y a : X) :=
  ∀ v w, Q x v → IntrinsicSum Q y v w → Q a w
```

### [sh_probe](ReturnShiftTest.lean#L44)

Definition

```lean
def sh_probe (K : X → X → X → Prop) (x y w : X) :=
  let Q := Links K
  (∃ a t, sh_keep Q x y a ∧ K a y t ∧ Q t w) ∧
  (∃ b u, sh_keep Q y x b ∧ K x b u ∧ Q u w)
```

### [sh_table](ReturnShiftTest.lean#L51)

Definition

```lean
def sh_table (K : X → X → X → Prop) (x y z : X) :=
  (∃ a b, K a b z) ∧ ∀ w, Links K z w ↔ sh_probe K x y w
```

### [sh_shift](ReturnShiftTest.lean#L54)

Theorem

```lean
theorem sh_shift (p : Spine Q e f o) (g : RowChart Q e f o a y x) :
    sh_keep Q x y a
```

### [sh_away](ReturnShiftTest.lean#L58)

Theorem

```lean
theorem sh_away (p : Spine Q e f o) (g : sh_keep Q x y a)
    (back : IntrinsicSum Q y v o) : ¬ Q x v
```

### [sh_exists](ReturnShiftTest.lean#L63)

Theorem

```lean
theorem sh_exists (p : Spine Q e f o) (anc : Anchor Q e)
    (g : sh_keep Q x y a) : ∃ b, RowChart Q e f o b y x
```

### [sh_distinct](ReturnShiftTest.lean#L68)

Theorem

```lean
theorem sh_distinct (p : Spine Q e f o) (ne : a≠b)
    (ha : IntrinsicSum Q y a u) (hb : IntrinsicSum Q y b v) : u≠v
```

## ReturnShiftFork

### [sh_fork](ReturnShiftFork.lean#L36)

Theorem

```lean
theorem sh_fork (r : ReturnsAt K e f o) (nx : x≠o) :
    ∃ a b, a≠b ∧ Links K x a ∧ Links K x b
```

### [sh_pin](ReturnShiftFork.lean#L51)

Theorem

```lean
theorem sh_pin (r : ReturnsAt K e f o) (ne : a≠b)
    (xa : Links K x a) (xb : Links K x b) (ya : Links K y a) (yb : Links K y b) :
    ¬ ¬ x=y
```

### [sh_pin_row](ReturnShiftFork.lean#L57)

Theorem

```lean
theorem sh_pin_row (r : ReturnsAt K e f o) (ne : a≠b)
    (xa : Links K x a) (xb : Links K x b) (ya : Links K y a) (yb : Links K y b) :
    SameRow (Links K) x y
```

## ReturnShiftRead

### [sh_pre](ReturnShiftRead.lean#L40)

Theorem

```lean
theorem sh_pre (r : ReturnsAt K e f o) :
    Agree (Predecessor (Links K) e f o K) (Dual (Links K) e false)
```

### [sh_pre_flip](ReturnShiftRead.lean#L50)

Theorem

```lean
theorem sh_pre_flip (r : ReturnsAt K e f o)
    (xy : Dual (Links K) e false x y u) (yx : Dual (Links K) e false y x v) :
    Adjoint (Links K) e f u v
```

### [sh_pre_total](ReturnShiftRead.lean#L58)

Theorem

```lean
theorem sh_pre_total (r : ReturnsAt K e f o) : ∀ x y,
    (∃ a, RowChart (Links K) e f o a y x) ∨ (¬ ∃ a, RowChart (Links K) e f o a y x)
```

## ReturnShiftForce

### [sh_two](ReturnShiftForce.lean#L39)

Theorem

```lean
theorem sh_two (r : ReturnsAt K e f o)
    (g : RowChart (Links K) e f o b y x) (ne : i≠j)
    (xi : Links K x i) (xj : Links K x j)
    (iu : IntrinsicSum (Links K) y i u) (jv : IntrinsicSum (Links K) y j v)
    (au : Links K a u) (av : Links K a v) : RowChart (Links K) e f o a y x
```

### [sh_force](ReturnShiftForce.lean#L53)

Theorem

```lean
theorem sh_force (r : ReturnsAt K e f o) (nx : x≠o) :
    sh_keep (Links K) x y a ↔ RowChart (Links K) e f o a y x
```

### [sh_finite](ReturnShiftForce.lean#L66)

Theorem

```lean
theorem sh_finite (r : ReturnsAt K e f o) (nx : x≠o) :
    sh_keep (Links K) x y a ↔ ¬ Links K a y ∧
      ∃ i j u v, i≠j ∧ Links K x i ∧ Links K x j ∧
        IntrinsicSum (Links K) y i u ∧ IntrinsicSum (Links K) y j v ∧
        Links K a u ∧ Links K a v
```

## ReturnShiftSparse

### [sh_cross](ReturnShiftSparse.lean#L38)

Theorem

```lean
theorem sh_cross (p : Spine Q e f o) (ne : i≠j)
    (xi : Q x i) (xj : Q x j)
    (iu : IntrinsicSum Q y i u) (jv : IntrinsicSum Q y j v)
    (au : Q a u) (av : Q a v) : ¬ Q a y
```

### [sh_two_iff](ReturnShiftSparse.lean#L55)

Theorem

```lean
theorem sh_two_iff (r : ReturnsAt K e f o) :
    sh_keep (Links K) x y a ↔
      ((∃ t, Links K x t) → ∃ i j u v, i≠j ∧ Links K x i ∧ Links K x j ∧
        IntrinsicSum (Links K) y i u ∧ IntrinsicSum (Links K) y j v ∧
        Links K a u ∧ Links K a v)
```

## ReturnShiftBoth

### [sh_both](ReturnShiftBoth.lean#L39)

Theorem

```lean
theorem sh_both (r : ReturnsAt K e f o) (h : Dual (Links K) e false x y t)
    (nt : ¬ Origin (Links K) t) :
    ∃ a b, RowChart (Links K) e f o a y x ∧ RowChart (Links K) e f o b x y ∧
      K a y t ∧ K x b t
```

### [sh_probe_of](ReturnShiftBoth.lean#L54)

Theorem

```lean
theorem sh_probe_of (r : ReturnsAt K e f o) (h : Dual (Links K) e false x y t)
    (tw : Links K t w) : sh_probe K x y w
```

### [sh_empty](ReturnShiftBoth.lean#L61)

Theorem

```lean
theorem sh_empty (r : ReturnsAt K e f o) (y : X) :
    Dual (Links K) e false o y e
```

## ReturnShiftOutput

### [sh_profile](ReturnShiftOutput.lean#L39)

Theorem

```lean
theorem sh_profile (r : ReturnsAt K e f o)
    (h : Dual (Links K) e false x y t) (w : X) :
    Links K t w ↔ sh_probe K x y w
```

### [sh_same](ReturnShiftOutput.lean#L56)

Theorem

```lean
theorem sh_same (r : ReturnsAt K e f o) (c : K a b u) (d : K x y v)
    (g : SameRow (Links K) u v) : u=v
```

### [sh_exact](ReturnShiftOutput.lean#L66)

Theorem

```lean
theorem sh_exact (r : ReturnsAt K e f o) :
    Agree (sh_table K) (Dual (Links K) e false)
```

## ReturnShiftPair

### [sh_partner](ReturnShiftPair.lean#L41)

Theorem

```lean
theorem sh_partner (r : ReturnsAt K e f o) : Partners K (sh_table K) e f o
```

### [sh_choose](ReturnShiftPair.lean#L47)

Theorem

```lean
theorem sh_choose (r : ReturnsAt K e f o) :
    Partners K L e f o ↔ Agree L (sh_table K)
```

### [sh_derive](ReturnShiftPair.lean#L58)

Theorem

```lean
theorem sh_derive (r : ReturnsAt K e f o) :
    kc_trial K (sh_table K) e f o ∧ kc_product K (sh_table K) e o ∧
      ∀ x y z, sh_table K x y z ↔ ∃ a d,
        IntrinsicSum (Links K) x a o ∧ K a y d ∧
        ((Origin (Links K) d ∧ Origin (Links K) z) ∨ Projective.inverse (Links K) e d z)
```

### [sh_cell](ReturnShiftPair.lean#L68)

Theorem

```lean
theorem sh_cell (du : Partners K L e f o) (g : RowChart (Links K) e f o x y a) :
    K x y t ↔ L a y t
```

## ReturnShiftEdge

### [sh_fix](ReturnShiftEdge.lean#L38)

Theorem

```lean
theorem sh_fix (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) (fixed : FlipLabel (Links K) e z z) : L x y z ↔ K x b z
```

### [sh_const](ReturnShiftEdge.lean#L49)

Theorem

```lean
theorem sh_const (du : Partners K L e f o) :
    ConstantRow L z w ↔ z=o ∧ w=e
```

### [sh_direct](ReturnShiftEdge.lean#L67)

Theorem

```lean
theorem sh_direct (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) : KernelEdges L x y ↔ Links K x b
```

### [sh_col](ReturnShiftEdge.lean#L78)

Theorem

```lean
theorem sh_col (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) : Links L x y ↔ Links K x b
```

### [sh_edge](ReturnShiftEdge.lean#L89)

Theorem

```lean
theorem sh_edge (du : Partners K L e f o) (xa : IntrinsicSum (Links K) x a o)
    (y : X) : Links L x y ↔ Links K a y
```

## ReturnShiftSum

### [sh_probes](ReturnShiftSum.lean#L41)

Theorem

```lean
theorem sh_probes (p : Spine Q e f o) {R : X → X → Prop}
    (col : ∀ {y b}, IntrinsicSum Q y b o → ∀ x, R x y ↔ Q x b)
    (T : X → X → X → Prop) : ProbeSum R T ↔ ProbeSum Q T
```

### [sh_sum](ReturnShiftSum.lean#L88)

Theorem

```lean
theorem sh_sum (du : Partners K L e f o) (x y z : X) :
    IntrinsicSum (Links L) x y z ↔ IntrinsicSum (Links K) x y z
```

## ReturnShiftChange

### [sh_change](ReturnShiftChange.lean#L41)

Theorem

```lean
theorem sh_change (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o) :
    sh_keep (Links L) x y a ↔ sh_keep (Links K) x b a
```

### [sh_back](ReturnShiftChange.lean#L57)

Theorem

```lean
theorem sh_back (du : Partners K L e f o) (nx : x≠o) :
    sh_keep (Links L) x y a ↔ RowChart (Links K) e f o x y a
```

### [sh_back_of](ReturnShiftChange.lean#L65)

Theorem

```lean
theorem sh_back_of (du : Partners K L e f o) (h : RowChart (Links K) e f o x y a) :
    sh_keep (Links L) x y a
```

## ReturnShiftReverse

### [sh_old_both](ReturnShiftReverse.lean#L41)

Theorem

```lean
theorem sh_old_both (du : Partners K L e f o) (h : K x y t)
    (hit : Links L t w) :
    ∃ a b, RowChart (Links K) e f o x y a ∧ RowChart (Links K) e f o y x b ∧
      L a y t ∧ L x b t
```

### [sh_old_same](ReturnShiftReverse.lean#L63)

Theorem

```lean
theorem sh_old_same (du : Partners K L e f o) (h : L a b z) (g : K x y t)
    (row : SameRow (Links L) z t) : z=t
```

## ReturnShiftOnce

### [sh_diagonal_stop](ReturnShiftOnce.lean#L38)

Theorem

```lean
theorem sh_diagonal_stop (s : OrbitSource K e f o) (read : JointRead K e f o e e t) :
    TableReturnTo (Links K) K e f o t
```

### [sh_once](ReturnShiftOnce.lean#L49)

Theorem

```lean
theorem sh_once : ReturnsAt K e f o ↔
    ProbeFrame K e f o ∧ OrbitSeparated K e ∧
    PathEquation K e f o (K e e) ∧
    ∀ t, K e e t → JointRead K e f o e e t
```

### [sh_shared](ReturnShiftOnce.lean#L67)

Theorem

```lean
theorem sh_shared (s : OrbitSource K e f o) :
    (∃ t, K e e t ∧ JointRead K e f o e e t) ↔ Subtable (Renew (Links K) e f o) K
```

### [sh_roles_source](ReturnShiftOnce.lean#L83)

Theorem

```lean
theorem sh_roles_source (g : DiagonalClosed (Links K) K e f o)
    (roles : ∀ {x y}, Role K x y → SameRow (Links K) x y) :
    OrbitSource K e f o
```

### [sh_shared_gap](ReturnShiftOnce.lean#L145)

Theorem

```lean
theorem sh_shared_gap (r : ReturnsAt K e f o) :
    ∃ L, Equivalent (Links K) (Links L) ∧
      (∀ D, Transport K D ↔ Transport L D) ∧ Subtable K L ∧ ¬ Subtable L K ∧
      ProbeFrame L e f o ∧ OrbitSeparated L e ∧ PathEquation L e f o (L e e) ∧
      (∃ t, L e e t ∧ JointRead L e f o e e t) ∧ ¬ WholeComparison L
```

### [sh_some_fails](ReturnShiftOnce.lean#L190)

Theorem

```lean
theorem sh_some_fails :
    ∃ (X : Type) (L : X → X → X → Prop) (e f o : X),
      ProbeFrame L e f o ∧ OrbitSeparated L e ∧ PathEquation L e f o (L e e) ∧
      (∃ t, L e e t ∧ JointRead L e f o e e t) ∧ ¬ ReturnsAt L e f o
```

## ReturnShiftDual

### [sh_reverse_profile](ReturnShiftDual.lean#L40)

Theorem

```lean
theorem sh_reverse_profile (du : Partners K L e f o) (h : K x y t) (w : X) :
    Links L t w ↔ sh_probe L x y w
```

### [sh_reverse](ReturnShiftDual.lean#L60)

Theorem

```lean
theorem sh_reverse (du : Partners K L e f o) : Agree (sh_table L) K
```

### [sh_involution](ReturnShiftDual.lean#L71)

Theorem

```lean
theorem sh_involution (r : ReturnsAt K e f o) :
    Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K)
```

## ReturnShiftSymmetry

### [sh_transport](ReturnShiftSymmetry.lean#L41)

Theorem

```lean
theorem sh_transport (c : Corresponds D K L) :
    Corresponds D (sh_table K) (sh_table L)
```

### [sh_congr](ReturnShiftSymmetry.lean#L69)

Theorem

```lean
theorem sh_congr (g : Agree K L) : Agree (sh_table K) (sh_table L)
```

### [sh_across](ReturnShiftSymmetry.lean#L74)

Theorem

```lean
theorem sh_across (du : Partners K L e f o) (dv : Partners A B i j k) :
    Corresponds D K A ↔ Corresponds D L B
```

### [sh_symmetry](ReturnShiftSymmetry.lean#L83)

Theorem

```lean
theorem sh_symmetry (du : Partners K L e f o) :
    Corresponds D K K ↔ Corresponds D L L
```

## ReturnShiftUnmarked

### [sh_unmarked](ReturnShiftUnmarked.lean#L41)

Theorem

```lean
theorem sh_unmarked : (∃ e f o, Partners K L e f o) ↔
    WholeComparison K ∧ Agree L (sh_table K)
```

### [sh_both_orders](ReturnShiftUnmarked.lean#L51)

Theorem

```lean
theorem sh_both_orders :
    ((∃ e f o, Partners K L e f o) ∨ ∃ e f o, Partners L K e f o) ↔
      (WholeComparison K ∨ WholeComparison L) ∧
      Agree (sh_table K) L ∧ Agree (sh_table L) K
```

### [sh_read_sign](ReturnShiftUnmarked.lean#L65)

Theorem

```lean
theorem sh_read_sign (du : Partners K L e f o) :
    (¬ ∃ x, KernelEdges K x x) ∧ (∃ x, KernelEdges L x x) ∧ ¬ WholeComparison L
```

## ReturnShiftCycle

### [sh_period](ReturnShiftCycle.lean#L42)

Theorem

```lean
theorem sh_period (g : Agree (sh_table K) L) (h : Agree (sh_table L) K)
    (diff : ¬ Agree K L) (F : Nat → X → X → X → Prop)
    (start : Agree (F 0) K)
    (step : ∀ n, Agree (F n.succ) (sh_table (F n))) (n : Nat) :
    ((Agree (F n) K ∧ Agree (F n.succ) L) ∨ (Agree (F n) L ∧ Agree (F n.succ) K)) ∧
    Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n)
```

### [sh_cycle](ReturnShiftCycle.lean#L68)

Theorem

```lean
theorem sh_cycle (du : Partners K L e f o) :
    Agree (sh_table K) L ∧ Agree (sh_table L) K ∧
    Agree (sh_table (sh_table K)) K ∧ Agree (sh_table (sh_table L)) L ∧
    ¬ Agree K L ∧ (∀ D, Corresponds D K K ↔ Corresponds D L L) ∧
    (∀ x y z, IntrinsicSum (Links K) x y z ↔ IntrinsicSum (Links L) x y z) ∧
    ConstantRow K o e ∧ ConstantRow L o e
```

## ReturnShiftLive

### [sh_keep_iff](ReturnShiftLive.lean#L39)

Theorem

```lean
theorem sh_keep_iff (g : Equivalent Q M) :
    sh_keep Q x y a ↔ sh_keep M x y a
```

### [sh_unique_new](ReturnShiftLive.lean#L47)

Theorem

```lean
theorem sh_unique_new (du : Partners K L e f o) (c : L x y t) (d : L x y z) : t=z
```

### [sh_forward_live](ReturnShiftLive.lean#L52)

Theorem

```lean
theorem sh_forward_live (du : Partners K L e f o) (x y : X) :
    ¬ L x y o ↔
      (∃ a, sh_keep (Links K) x y a ∧ ¬ K a y o) ∧
      (∃ b, sh_keep (Links K) y x b ∧ ¬ K x b o)
```

### [sh_backward_live](ReturnShiftLive.lean#L74)

Theorem

```lean
theorem sh_backward_live (du : Partners K L e f o) (x y : X) :
    ¬ K x y o ↔
      (∃ a, sh_keep (Links L) x y a ∧ ¬ L a y o) ∧
      (∃ b, sh_keep (Links L) y x b ∧ ¬ L x b o)
```

## ReturnShiftTiny

### [sh_three_column](ReturnShiftTiny.lean#L37)

Theorem

```lean
theorem sh_three_column (r : ReturnsAt K e f o) :
    ∃ x t, K x e o ∧ K o e e ∧ K e e t ∧ o≠e ∧ t≠o ∧ t≠e
```

### [sh_three](ReturnShiftTiny.lean#L49)

Theorem

```lean
theorem sh_three (w : WholeComparison K) :
    ∃ a b c, LabelUse K a ∧ LabelUse K b ∧ LabelUse K c ∧ a≠b ∧ c≠a ∧ c≠b
```

### [sh_not_tiny](ReturnShiftTiny.lean#L55)

Theorem

```lean
theorem sh_not_tiny (g : ∀ x y z, K x y z → z=o ∨ z=e) : ¬ WholeComparison K
```

## ReturnShiftBinary

### [sh_bin](ReturnShiftBinary.lean#L37)

Definition

```lean
def sh_bin (K : X → X → X → Prop) (e o x y z : X) :=
  (K x y o ∧ z=o) ∨ (¬ K x y o ∧ z=e)
```

### [sh_bin_law](ReturnShiftBinary.lean#L43)

Theorem

```lean
theorem sh_bin_law (test : ∀ x y, K x y o ↔ Links K x y)
    (pin : ∀ x, Origin (Links K) x ↔ x=o) (hit : ∃ a, Links K e a) :
    Equivalent (Links (sh_bin K e o)) (Links K) ∧
    (∀ z w, ConstantRow (sh_bin K e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin K e o a b e) ∧ (∃ a b, sh_bin K e o a b o)
```

### [sh_bin_old](ReturnShiftBinary.lean#L73)

Theorem

```lean
theorem sh_bin_old (r : ReturnsAt K e f o) :
    Equivalent (Links (sh_bin K e o)) (Links K) ∧
    (∀ z w, ConstantRow (sh_bin K e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin K e o a b e) ∧ (∃ a b, sh_bin K e o a b o)
```

### [sh_bin_new](ReturnShiftBinary.lean#L81)

Theorem

```lean
theorem sh_bin_new (du : Partners K L e f o) :
    Equivalent (Links (sh_bin L e o)) (Links L) ∧
    (∀ z w, ConstantRow (sh_bin L e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin L e o a b e) ∧ (∃ a b, sh_bin L e o a b o)
```

## ReturnShiftShrink

### [sh_bin_miss](ReturnShiftShrink.lean#L41)

Theorem

```lean
theorem sh_bin_miss : ¬ WholeComparison (sh_bin K e o)
```

### [sh_shrink](ReturnShiftShrink.lean#L47)

Theorem

```lean
theorem sh_shrink (g : Equivalent (Links (sh_bin K e o)) (Links K))
    (ee : ∃ a b, sh_bin K e o a b e) (oo : ∃ a b, sh_bin K e o a b o)
    (zero : Origin (Links K) o) (unit : ¬ Origin (Links K) e)
    (split : ∀ x y, L x y o ∨ ¬ L x y o)
    (live : ∀ x y, ¬ L x y o ↔
      (∃ a, sh_keep (Links K) x y a ∧ ¬ K a y o) ∧
      (∃ b, sh_keep (Links K) y x b ∧ ¬ K x b o)) :
    Agree (sh_table (sh_bin K e o)) (sh_bin L e o)
```

## ReturnShiftCounter

### [sh_total_bin](ReturnShiftCounter.lean#L41)

Theorem

```lean
theorem sh_total_bin (split : ∀ x y, K x y o ∨ ¬ K x y o) (e : X) (x y : X) :
    ∃ z, sh_bin K e o x y z ∧ ∀ t, sh_bin K e o x y t → t=z
```

### [sh_bin_steps](ReturnShiftCounter.lean#L49)

Theorem

```lean
theorem sh_bin_steps (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Agree (sh_table A) B ∧ Agree (sh_table B) A ∧
    (∀ x y, ∃ z, A x y z ∧ ∀ t, A x y t → t=z) ∧
    (∀ x y, ∃ z, B x y z ∧ ∀ t, B x y t → t=z)
```

### [sh_step_preserves](ReturnShiftCounter.lean#L81)

Theorem

```lean
theorem sh_step_preserves (g : Agree (sh_table K) L) (h : Corresponds D K K) :
    Corresponds D L L
```

### [sh_counter](ReturnShiftCounter.lean#L88)

Theorem

```lean
theorem sh_counter (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Equivalent (Links A) (Links K) ∧ Equivalent (Links B) (Links L) ∧
    (∀ x z, ConstantRow A x z ↔ x=o ∧ z=e) ∧
    (∀ x z, ConstantRow B x z ↔ x=o ∧ z=e) ∧
    Agree (sh_table A) B ∧ Agree (sh_table B) A ∧ ¬ Agree A B ∧
    (∀ D, Corresponds D A A ↔ Corresponds D B B) ∧
    ¬ WholeComparison A ∧ ¬ WholeComparison B
```

## ReturnShiftMetric

### [sh_measure](ReturnShiftMetric.lean#L41)

Theorem

```lean
theorem sh_measure (v : Equivalent (KernelEdges A) (KernelEdges K))
    (row : ∀ x z, ConstantRow A x z ↔ ConstantRow K x z) :
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K)
```

### [sh_bin_metric](ReturnShiftMetric.lean#L53)

Theorem

```lean
theorem sh_bin_metric (ne : e≠o)
    (v : ∀ x z, ConstantRow (sh_bin K e o) x z ↔ x=o ∧ z=e)
    (h : ∀ x z, ConstantRow K x z ↔ x=o ∧ z=e) :
    Agree (ReadQ (sh_bin K e o)) (ReadQ K) ∧ Agree (ReadS (sh_bin K e o)) (ReadS K)
```

### [sh_all_metric](ReturnShiftMetric.lean#L67)

Theorem

```lean
theorem sh_all_metric (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) ∧
    Agree (ReadQ B) (ReadQ K) ∧ Agree (ReadS B) (ReadS K)
```

## ReturnShiftRun

### [sh_lost](ReturnShiftRun.lean#L41)

Theorem

```lean
theorem sh_lost (r : ReturnsAt K e f o) :
    ∃ t, K e e t ∧ ¬ sh_bin K e o e e t ∧ sh_bin K e o e e e ∧ ¬ K e e e
```

### [sh_metric_along](ReturnShiftRun.lean#L48)

Theorem

```lean
theorem sh_metric_along (g : Agree A B)
    (q : Agree (ReadQ B) (ReadQ K)) (s : Agree (ReadS B) (ReadS K)) :
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K)
```

### [sh_bin_run](ReturnShiftRun.lean#L57)

Theorem

```lean
theorem sh_bin_run (du : Partners K L e f o)
    (F : Nat → X → X → X → Prop) (start : Agree (F 0) (sh_bin K e o))
    (step : ∀ n, Agree (F n.succ) (sh_table (F n))) (n : Nat) :
    Agree (sh_table (sh_table (F n))) (F n) ∧ ¬ Agree (sh_table (F n)) (F n) ∧
    Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
    (∀ x z, ReadS (F n) x x z ↔ z=e) ∧ ¬ WholeComparison (F n)
```

## ReturnShiftSelection

### [sh_joint](ReturnShiftSelection.lean#L43)

Theorem

```lean
theorem sh_joint : Partners K L e f o ↔
    ProbeFrame K e f o ∧ OrbitSeparated K e ∧ PathEquation K e f o (K e e) ∧
    (∀ t, K e e t → JointRead K e f o e e t) ∧ Agree L (sh_table K)
```

### [sh_select](ReturnShiftSelection.lean#L57)

Theorem

```lean
theorem sh_select (w : WholeComparison K) :
    let Q := Links K
    let L := sh_table K
    ∃ e f o, ReturnsAt K e f o ∧ Partners K L e f o ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table L) K ∧ ¬ Agree K L ∧
      ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
        IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
        K x x d ∧ L a x z ∧ Times Q e f d z e ∧
        ∀ m n : Nat, (Power Q e f t m d ∧
          ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3)
```

### [sh_base](ReturnShiftSelection.lean#L77)

Theorem

```lean
theorem sh_base (base : dg_base Q e o) :
    ∃ K f, Equivalent Q (KernelEdges K) ∧ WholeComparison K ∧
      Partners K (sh_table K) e f o ∧ Agree (sh_table (sh_table K)) K ∧
      ∀ A B i j, Equivalent Q (KernelEdges A) → Partners A B e i j →
        j=o ∧ Agree A K ∧ Agree B (sh_table K)
```

### [sh_record](ReturnShiftSelection.lean#L92)

Theorem

```lean
theorem sh_record (r : ReturnsAt K e f o) (n : Nat) :
    let L := sh_table K
    fold_record K n (Partners K L e f o ∧ Agree (sh_table L) K ∧ ¬ Agree K L ∧
      (∀ D, Corresponds D K K ↔ Corresponds D L L) ∧
      (∀ A, Partners K A e f o ↔ Agree A L) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ IntrinsicChart K e f o ∧ PointLogic K)
```

## ReturnShiftModels

### [sh_model](ReturnShiftModels.lean#L44)

Theorem

```lean
theorem sh_model :
    ∃ (X : Type) (K L A B : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      Partners K L e f o ∧ ir_datum (Links K) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table K) L ∧ Agree (sh_table L) K ∧ ¬ Agree K L ∧
      Equivalent (Links A) (Links K) ∧ Equivalent (Links B) (Links L) ∧
      Agree (sh_table A) B ∧ Agree (sh_table B) A ∧ ¬ Agree A B ∧
      (∀ x y, ∃ z, A x y z ∧ ∀ t, A x y t → t=z) ∧
      (∀ x y, ∃ z, B x y z ∧ ∀ t, B x y t → t=z) ∧
      Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) ∧
      Agree (ReadQ B) (ReadQ K) ∧ Agree (ReadS B) (ReadS K) ∧
      ¬ WholeComparison A ∧ ¬ WholeComparison B
```

### [sh_gap](ReturnShiftModels.lean#L66)

Theorem

```lean
theorem sh_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      WholeComparison K ∧ Partners K (sh_table K) e f o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      kc_fresh K e f o ∧ (¬ ∃ h, kc_cut K e f o e h) ∧ ¬ ir_datum (Links K)
```

### [sh_evaluation](ReturnShiftModels.lean#L78)

Theorem

```lean
theorem sh_evaluation :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X)
      (F : Nat → X → X → X → Prop),
      ReturnsAt K e f o ∧ ir_datum (Links K) ∧
      (∃ t, K e e t ∧ ¬ F 0 e e t ∧ F 0 e e e ∧ ¬ K e e e) ∧
      ∀ n : Nat, Agree (F n.succ) (sh_table (F n)) ∧
        Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n) ∧
        Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
        (∀ x z, ReadS (F n) x x z ↔ z=e) ∧ ¬ WholeComparison (F n)
```
