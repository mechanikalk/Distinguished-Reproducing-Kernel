# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [trans-audit.json](trans-audit.json).

## ReturnTransBase

### [tr_step](ReturnTransBase.lean#L39)

Definition

```lean
def tr_step (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
  (∃ f u v, sx_quiet Q e f ∧ M u v ∧ Q u f ∧ Q v f) ∧
  ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### [tr_calibrate](ReturnTransBase.lean#L45)

Theorem

```lean
theorem tr_calibrate (zero : Origin Q o) (step : tr_step Q e o M) :
    ∃ a, M a o ∧ Q a e
```

### [tr_live](ReturnTransBase.lean#L50)

Theorem

```lean
theorem tr_live (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ Origin Q e
```

### [tr_resolve](ReturnTransBase.lean#L57)

Theorem

```lean
theorem tr_resolve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y
```

### [tr_self](ReturnTransBase.lean#L68)

Theorem

```lean
theorem tr_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ sx_quiet Q e e
```

### [tr_move](ReturnTransBase.lean#L77)

Theorem

```lean
theorem tr_move (s : Equivalent Q (Links K)) (step : tr_step Q e o M) :
    tr_step (Links K) e o M
```

## ReturnTransLines

### [tr_perp](ReturnTransLines.lean#L37)

Theorem

```lean
theorem tr_perp (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x : X) :
    ∃ k, ¬ Origin L k ∧ sx_quiet L k x
```

### [tr_join_line](ReturnTransLines.lean#L54)

Theorem

```lean
theorem tr_join_line (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x y : X) :
    ∃ k, ¬ Origin L k ∧ Same L k x y
```

## ReturnTransShorten

### [tr_away](ReturnTransShorten.lean#L39)

Theorem

```lean
theorem tr_away (ho : Origin L o) (ax : AxisOrbit K e o)
    (self : ¬ sx_quiet L e e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) :
    ¬ Aligned L e f
```

### [tr_shorten](ReturnTransShorten.lean#L52)

Theorem

```lean
theorem tr_shorten (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (fz : sx_quiet L f z) :
    Aligned L e z
```

### [tr_local](ReturnTransShorten.lean#L66)

Theorem

```lean
theorem tr_local (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y)
    (xy : sx_quiet L x y) (yz : sx_quiet L y z) : Aligned L x z
```

## ReturnTransMeet

### [tr_test](ReturnTransMeet.lean#L40)

Theorem

```lean
theorem tr_test (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (x : X) :
    (∃ t, Radial L k t ∧ L x t) ∨ sx_quiet L k x
```

### [tr_meet](ReturnTransMeet.lean#L64)

Theorem

```lean
theorem tr_meet (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (uf : L u f) (x : X) :
    ∃ w, L w f ∧ Same L k x w
```

## ReturnTransLayers

### [tr_layers](ReturnTransLayers.lean#L38)

Theorem

```lean
theorem tr_layers (s : Equivalent Q (Links K)) (r : sx_return Q e) :
    sx_return (Links K) e
```

### [tr_filled](ReturnTransLayers.lean#L58)

Theorem

```lean
theorem tr_filled (ho : Origin (Links K) o) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ea : Links K e a) (nf : ¬ Origin (Links K) f) :
    ∃ u, Links K u f
```

## ReturnTransDetect

### [tr_detect](ReturnTransDetect.lean#L41)

Theorem

```lean
theorem tr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) : Detects L f k
```

### [tr_fixed](ReturnTransDetect.lean#L61)

Theorem

```lean
theorem tr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e) (nf : ¬ Origin L f)
    (ef : sx_quiet L e f) (wf : L w f) (wz : M w z) (same : SameRow L w z) :
    False
```

## ReturnTransSlide

### [tr_slide](ReturnTransSlide.lean#L42)

Theorem

```lean
theorem tr_slide (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f) : Slide L f M
```

### [tr_every](ReturnTransSlide.lean#L68)

Theorem

```lean
theorem tr_every (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f)
    (nk : ¬ Origin L k) (ek : sx_quiet L e k) : Slide L k M
```

## ReturnTransGlobal

### [tr_all](ReturnTransGlobal.lean#L40)

Theorem

```lean
theorem tr_all (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e)
    (nk : ¬ Origin Q k) (ek : sx_quiet Q e k) : Slide Q k M
```

### [tr_previous](ReturnTransGlobal.lean#L57)

Theorem

```lean
theorem tr_previous (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : sx_step Q e o
```

### [tr_geometric](ReturnTransGlobal.lean#L64)

Theorem

```lean
theorem tr_geometric (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : ge_shift Q e o
```

### [tr_extract](ReturnTransGlobal.lean#L76)

Theorem

```lean
theorem tr_extract (g : ir_base Q e o)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) :
    ∃ M, tr_step Q e o M
```

## ReturnTransOrigin

### [tr_mark](ReturnTransOrigin.lean#L39)

Definition

```lean
def tr_mark (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Radial Q e o ∧ ¬ Q e e ∧ ∃ a, M a o ∧ Q a e
```

### [tr_active](ReturnTransOrigin.lean#L42)

Theorem

```lean
theorem tr_active (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (mark : tr_mark Q e o M) :
    ¬ Origin Q e ∧ e≠o ∧ sx_quiet Q e o ∧ ¬ sx_quiet Q e e
```

### [tr_origin](ReturnTransOrigin.lean#L61)

Theorem

```lean
theorem tr_origin (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (mark : tr_mark Q e o M)
    (reach : ∀ b, Radial Q e b → b=o ∨ ∃ P R, sc_pair Q P R ∧ P e b) : Origin Q o
```

## ReturnTransChart

### [tr_chart](ReturnTransChart.lean#L38)

Definition

```lean
def tr_chart (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ tr_step Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    sx_return Q e ∧ sc_read Q e o (fun D => D)
```

### [tr_chart_all](ReturnTransChart.lean#L45)

Theorem

```lean
theorem tr_chart_all (g : tr_chart Q e o M) (nk : ¬ Origin Q k)
    (ek : sx_quiet Q e k) : Slide Q k M
```

### [tr_start](ReturnTransChart.lean#L53)

Theorem

```lean
theorem tr_start (g : tr_chart Q e o M) : ∃ i, Start Q e i o
```

### [tr_chart_of](ReturnTransChart.lean#L68)

Theorem

```lean
theorem tr_chart_of (st : Start Q e f o) : ∃ M, tr_chart Q e o M
```

### [tr_chart_iff](ReturnTransChart.lean#L77)

Theorem

```lean
theorem tr_chart_iff : (∃ M, tr_chart Q e o M) ↔ dg_base Q e o
```

## ReturnTransJoint

### [tr_joint](ReturnTransJoint.lean#L39)

Definition

```lean
def tr_joint (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ tr_mark Q e o M ∧ tr_step Q e o M ∧
    ge_axis Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

### [tr_restore](ReturnTransJoint.lean#L46)

Theorem

```lean
theorem tr_restore (h : tr_joint Q e o M) :
    Origin Q o ∧ sx_step Q e o ∧ ge_shift Q e o ∧
    ∀ k, ¬ Origin Q k → sx_quiet Q e k → Slide Q k M
```

### [tr_recover](ReturnTransJoint.lean#L62)

Theorem

```lean
theorem tr_recover (h : tr_joint Q e o M) : ir_base Q e o ∧ sc_cycle Q e o
```

### [tr_joint_of](ReturnTransJoint.lean#L67)

Theorem

```lean
theorem tr_joint_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ M, tr_joint Q e o M
```

### [tr_joint_iff](ReturnTransJoint.lean#L76)

Theorem

```lean
theorem tr_joint_iff : (∃ M, tr_joint Q e o M) ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [tr_binary](ReturnTransJoint.lean#L79)

Theorem

```lean
theorem tr_binary : (∃ e o M, tr_joint Q e o M) ↔ ir_datum Q
```

## ReturnTransPlane

### [tr_axis](ReturnTransPlane.lean#L39)

Definition

```lean
def tr_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    (∃ D T, sc_pair Q D T ∧ D e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [tr_plane](ReturnTransPlane.lean#L43)

Definition

```lean
def tr_plane (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ tr_mark Q e o M ∧ tr_step Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    sx_return Q e ∧ tr_axis Q e o
```

### [tr_zero](ReturnTransPlane.lean#L48)

Theorem

```lean
theorem tr_zero (h : tr_plane Q e o M) : Origin Q o
```

### [tr_orbit](ReturnTransPlane.lean#L51)

Theorem

```lean
theorem tr_orbit (h : tr_plane Q e o M) : AxisOrbit (sx_edges Q e o) e o
```

### [tr_spine](ReturnTransPlane.lean#L65)

Theorem

```lean
theorem tr_spine (h : tr_plane Q e o M) : ∃ f, Spine Q e f o ∧ Anchor Q e
```

### [tr_slide_all](ReturnTransPlane.lean#L79)

Theorem

```lean
theorem tr_slide_all (h : tr_plane Q e o M) (nk : ¬ Origin Q k)
    (ek : sx_quiet Q e k) : Slide Q k M
```

## ReturnTransEarly

### [tr_early_add](ReturnTransEarly.lean#L38)

Theorem

```lean
theorem tr_early_add (g : tr_plane Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y
```

### [tr_early_increment](ReturnTransEarly.lean#L56)

Theorem

```lean
theorem tr_early_increment (g : tr_plane Q e o M) (p : Spine Q e f o)
    (rx : Radial Q e x) (y : X) : M x y ↔ Plus Q e f e x y
```

### [tr_early_free](ReturnTransEarly.lean#L69)

Theorem

```lean
theorem tr_early_free (g : tr_plane Q e o M) (xy : M x y) : ¬ SameRow Q x y
```

### [tr_early_same](ReturnTransEarly.lean#L80)

Theorem

```lean
theorem tr_early_same (g : tr_plane Q e o M) (h : tr_plane Q e o N)
    (xy : M x y) (xz : N x z) : SameRow Q y z
```

## ReturnTransOrder

### [tr_weaken](ReturnTransOrder.lean#L37)

Theorem

```lean
theorem tr_weaken (g : tr_chart Q e o M) : tr_plane Q e o M
```

### [tr_cross_of](ReturnTransOrder.lean#L48)

Theorem

```lean
theorem tr_cross_of (st : Start Q e f o) (ae : Q a e)
    (m : sc_pair Q M N) : ge_cross Q e M N
```

### [tr_order](ReturnTransOrder.lean#L61)

Theorem

```lean
theorem tr_order (g : tr_plane Q e o M) (p : Spine Q e f o)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) : Abelian Q e f
```

### [tr_order_iff](ReturnTransOrder.lean#L88)

Theorem

```lean
theorem tr_order_iff : tr_chart Q e o M ↔
    tr_plane Q e o M ∧ ∀ D T, sc_pair Q D T → ge_cross Q e D T
```

## ReturnTransAddition

### [tr_add](ReturnTransAddition.lean#L39)

Theorem

```lean
theorem tr_add (g : tr_chart Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y
```

### [tr_increment](ReturnTransAddition.lean#L45)

Theorem

```lean
theorem tr_increment (g : tr_chart Q e o M) (st : Start Q e f o)
    (rx : Radial Q e x) (y : X) : M x y ↔ Plus Q e f e x y
```

### [tr_no_fixed](ReturnTransAddition.lean#L50)

Theorem

```lean
theorem tr_no_fixed (g : tr_chart Q e o M) (xy : M x y) : ¬ SameRow Q x y
```

### [tr_independent](ReturnTransAddition.lean#L53)

Theorem

```lean
theorem tr_independent (g : tr_chart Q e o M) (h : tr_chart Q e o N)
    (xy : M x y) (xz : N x z) : SameRow Q y z
```

## ReturnTransRecovery

### [tr_meter](ReturnTransRecovery.lean#L43)

Theorem

```lean
theorem tr_meter (g : tr_plane Q e o M) :
    (∀ D T, sc_pair Q D T → ge_cross Q e D T) ↔
    ∃ L, kp_answer Q e o L ∧ ∀ z, ReadS L o o z → z=e
```

### [tr_selection](ReturnTransRecovery.lean#L57)

Theorem

```lean
theorem tr_selection (g : tr_plane Q e o M)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K → WholeComparison K ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e)
```

### [tr_record](ReturnTransRecovery.lean#L72)

Theorem

```lean
theorem tr_record (h : tr_chart Q e o M) :
    let K := Dual Q e true
    ∃ f, ∀ n : Nat, fold_record K n
      (tr_plane Q e o M ∧ (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
       Start Q e f o ∧ (∀ x y, Radial Q e x → (M x y ↔ Plus Q e f e x y)) ∧
       ReturnsAt K e f o ∧ WholeComparison K ∧ Equivalent Q (Links K) ∧
       Agree (sh_table K) (Dual Q e false) ∧ Partners K (sh_table K) e f o ∧
       (∀ a, dg_uniform K a ↔ a=e) ∧ IntrinsicChart K e f o ∧ PointLogic K ∧
       Agree (ReadQ K) (Projective.quadrance Q e true) ∧
       Agree (ReadS K) (Projective.spread Q e true) ∧
       ∃ t d, Plus (Links K) e f e e t ∧ K e e d ∧
         ∀ k : Nat, Power (Links K) e f t k d ↔ k=3) ∧
      fold_record K n (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [tr_unmarked](ReturnTransRecovery.lean#L97)

Theorem

```lean
theorem tr_unmarked : (∃ e o M, tr_joint Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [tr_joint_record](ReturnTransRecovery.lean#L101)

Theorem

```lean
theorem tr_joint_record (h : tr_joint Q e o M) (n : Nat) :
    let K := Dual Q e true
    fold_record K n (tr_joint Q e o M ∧ Origin Q o ∧ sx_step Q e o ∧ ge_shift Q e o ∧
      (∀ k, ¬ Origin Q k → sx_quiet Q e k → Slide Q k M) ∧ Equivalent Q (Links K) ∧
      ir_table K ∧ (∀ j : Nat, ∀ P : Prop, fold_record K j P ↔ P))
```

## ReturnTransCompare

### [tr_local_unit](ReturnTransCompare.lean#L39)

Theorem

```lean
theorem tr_local_unit (g : tr_plane Q e o M) (h : tr_plane Q a b N)
    (xy : M x y) (xz : N x z) : SameRow Q y z ↔ e=a
```

### [tr_compare](ReturnTransCompare.lean#L57)

Theorem

```lean
theorem tr_compare (g : tr_chart Q e o M) (h : tr_chart Q a b N)
    (xy : M x y) (xz : N x z) :
    (SameRow Q y z ↔ Agree (Dual Q e true) (Dual Q a true)) ∧
    (SameRow Q y z ↔ Agree (Dual Q e false) (Dual Q a false))
```

### [tr_replies](ReturnTransCompare.lean#L81)

Theorem

```lean
theorem tr_replies {L : X → X → X → Prop}
    (g : tr_chart Q e o M) (h : tr_chart Q a b N)
    (r : FullReply (kp_seed Q e o) K) (s : FullReply (kp_seed Q a b) L)
    (xy : M x y) (xz : N x z) :
    SameRow Q y z ↔ Agree K L ∧ Agree (sh_table K) (sh_table L)
```

### [tr_return](ReturnTransCompare.lean#L99)

Theorem

```lean
theorem tr_return :
    ((∃ L u, FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
      ∀ z, ReadS L o o z ↔ z=u) ↔ ∃ M, tr_chart Q e o M) ∧
    ((∃ L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A)) ↔ ∃ M, tr_chart Q e o M)
```

## ReturnTransOpposite

### [tr_joint_chart](ReturnTransOpposite.lean#L36)

Theorem

```lean
theorem tr_joint_chart (t : Thin Q) (h : tr_joint Q e o M) : tr_chart Q e o M
```

### [tr_opposite](ReturnTransOpposite.lean#L44)

Theorem

```lean
theorem tr_opposite (t : Thin Q) (h : tr_joint Q e o M) :
    ∃ a N, a≠e ∧ tr_joint Q a o N ∧
      (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧
      ¬ Agree (Dual Q e false) (Dual Q a false) ∧
      (∀ D, Transport (Dual Q e true) D ↔ Transport (Dual Q a true) D) ∧
      ∃ D, ProbeSymmetry Q D ∧
        CoherentMove D Q Q e a (Dual Q e true) (Dual Q a true)
```

## ReturnTransModels

### [tr_model](ReturnTransModels.lean#L39)

Theorem

```lean
theorem tr_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ tr_joint Q e o M ∧ tr_chart Q e o M ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      ∃ a N, tr_joint Q a o N ∧ tr_chart Q a o N ∧
        (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
        (∀ x y z, M x y → N y z → SameRow Q x z) ∧
        ¬ Agree (Dual Q e true) (Dual Q a true) ∧
        ¬ Agree (Dual Q e false) (Dual Q a false)
```

### [tr_gap](ReturnTransModels.lean#L58)

Theorem

```lean
theorem tr_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      tr_plane (Links K) e o M ∧
      (∀ D T, sc_pair (Links K) D T → ge_cross (Links K) e D T) ∧
      Partners K (sh_table K) e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      ¬ ∃ a b N, tr_joint (Links K) a b N
```
