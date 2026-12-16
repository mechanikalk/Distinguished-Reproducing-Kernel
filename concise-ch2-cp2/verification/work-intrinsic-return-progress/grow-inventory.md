# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [grow-audit.json](grow-audit.json).

## ReturnGrowFoot

### [gr_foot](ReturnGrowFoot.lean#L38)

Theorem

```lean
theorem gr_foot (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (x : X) :
    ∃ w, Same L f o w ∧ Same L k x w
```

## ReturnGrowOrient

### [gr_orient](ReturnGrowOrient.lean#L34)

Theorem

```lean
theorem gr_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Orient (sx_edges Q e o) e
```

### [gr_axes](ReturnGrowOrient.lean#L44)

Theorem

```lean
theorem gr_axes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o
```

## ReturnGrowIntersection

### [gr_fixed](ReturnGrowIntersection.lean#L38)

Theorem

```lean
theorem gr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) (xy : M x y) (s : Same L k x y) :
    ∃ w, Radial L e w ∧ M w w
```

### [gr_split](ReturnGrowIntersection.lean#L64)

Theorem

```lean
theorem gr_split (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xy : M x y) :
    (∃ w, Radial L e w ∧ M w w) ∨ Same L f x y
```

## ReturnGrowDichotomy

### [gr_step_or](ReturnGrowDichotomy.lean#L38)

Theorem

```lean
theorem gr_step_or (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    (∃ x, Radial Q e x ∧ M x x) ∨ tr_step Q e o M
```

### [gr_step](ReturnGrowDichotomy.lean#L67)

Theorem

```lean
theorem gr_step (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (more : ∀ x, Radial Q e x → ¬ M x x) : tr_step Q e o M
```

## ReturnGrowTurnBase

### [gr_setup](ReturnGrowTurnBase.lean#L40)

Definition

```lean
def gr_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ Orient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)
```

### [gr_vertical](ReturnGrowTurnBase.lean#L49)

Theorem

```lean
theorem gr_vertical (h : gr_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b
```

### [gr_pin](ReturnGrowTurnBase.lean#L57)

Theorem

```lean
theorem gr_pin (h : gr_setup K e i o D) (hz : Origin L z) : z=o
```

### [gr_live](ReturnGrowTurnBase.lean#L61)

Theorem

```lean
theorem gr_live (h : gr_setup K e i o D) : ¬ Origin L i
```

### [gr_begin](ReturnGrowTurnBase.lean#L65)

Theorem

```lean
theorem gr_begin (h : gr_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z
```

### [gr_slide](ReturnGrowTurnBase.lean#L78)

Theorem

```lean
theorem gr_slide (h : gr_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y
```

### [gr_total](ReturnGrowTurnBase.lean#L94)

Theorem

```lean
theorem gr_total (h : gr_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u
```

### [gr_pair](ReturnGrowTurnBase.lean#L106)

Theorem

```lean
theorem gr_pair (h : gr_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y
```

### [gr_probes](ReturnGrowTurnBase.lean#L122)

Theorem

```lean
theorem gr_probes (h : gr_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u
```

## ReturnGrowTurnExchange

### [gr_incline](ReturnGrowTurnExchange.lean#L40)

Theorem

```lean
theorem gr_incline (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w
```

### [gr_level](ReturnGrowTurnExchange.lean#L59)

Theorem

```lean
theorem gr_level (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b
```

### [gr_read](ReturnGrowTurnExchange.lean#L83)

Theorem

```lean
theorem gr_read (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x
```

### [gr_track](ReturnGrowTurnExchange.lean#L92)

Theorem

```lean
theorem gr_track (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v
```

### [gr_relay](ReturnGrowTurnExchange.lean#L100)

Theorem

```lean
theorem gr_relay (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a
```

### [gr_push](ReturnGrowTurnExchange.lean#L111)

Theorem

```lean
theorem gr_push (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u
```

### [gr_case](ReturnGrowTurnExchange.lean#L143)

Theorem

```lean
theorem gr_case (h : gr_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a
```

### [gr_edge](ReturnGrowTurnExchange.lean#L152)

Theorem

```lean
theorem gr_edge (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v
```

### [gr_coupled](ReturnGrowTurnExchange.lean#L184)

Theorem

```lean
theorem gr_coupled (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i)
```

### [gr_swap](ReturnGrowTurnExchange.lean#L200)

Theorem

```lean
theorem gr_swap (h : gr_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a
```

## ReturnGrowTurnFrame

### [gr_exchange](ReturnGrowTurnFrame.lean#L40)

Theorem

```lean
theorem gr_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : Orient K e)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i D, Partner K f i ∧ gr_setup K e i o D
```

### [gr_detect](ReturnGrowTurnFrame.lean#L101)

Theorem

```lean
theorem gr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : Orient K e) (reach : sx_reach L e f) : Detects L e f
```

### [gr_distinguish](ReturnGrowTurnFrame.lean#L128)

Theorem

```lean
theorem gr_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e) (det : Detects L e f) :
    rl_detect L e f
```

### [gr_frame](ReturnGrowTurnFrame.lean#L138)

Theorem

```lean
theorem gr_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : Orient K e) (det : Detects L e f)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o
```

### [gr_spine](ReturnGrowTurnFrame.lean#L157)

Theorem

```lean
theorem gr_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : Orient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f)
    (one : ∃ b U, sc_turn Q U ∧ U f b ∧ Aligned Q e b) :
    ∃ i, Spine Q e i o ∧ Anchor Q e
```

### [gr_rows](ReturnGrowTurnFrame.lean#L183)

Theorem

```lean
theorem gr_rows (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (nf : ¬ Origin Q f) (sl : Slide Q f M) (ao : M a o) (oe : M o e) (ae : Q a e)
    (reach : sx_reach Q e f) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v
```

## ReturnGrowTurnJoint

### [gr_solve](ReturnGrowTurnJoint.lean#L38)

Theorem

```lean
theorem gr_solve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (h : rb_local Q e o) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f)
    (one : ∃ b U, sc_turn Q U ∧ U f b ∧ Aligned Q e b) : ir_base Q e o ∧ sc_cycle Q e o
```

### [gr_turn_slides](ReturnGrowTurnJoint.lean#L83)

Theorem

```lean
theorem gr_turn_slides (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e)
    (nk : ¬ Origin Q k) (ek : sx_quiet Q e k) : Slide Q k M
```

### [gr_turn_step](ReturnGrowTurnJoint.lean#L100)

Theorem

```lean
theorem gr_turn_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : sx_step Q e o
```

### [gr_joint](ReturnGrowTurnJoint.lean#L109)

Theorem

```lean
theorem gr_joint (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (one : ∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q e y ∧ ge_cross Q e D D) : ex_joint Q e o M
```

### [gr_one_of](ReturnGrowTurnJoint.lean#L125)

Theorem

```lean
theorem gr_one_of (h : ex_joint Q e o M) :
    ∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q e y ∧ ge_cross Q e D D
```

## ReturnGrowReturn

### [gr_base](ReturnGrowReturn.lean#L37)

Definition

```lean
def gr_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
    Aligned Q e y ∧ ge_cross Q e D D)
```

### [gr_return](ReturnGrowReturn.lean#L45)

Definition

```lean
def gr_return (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  gr_base Q e o M ∧ ∀ x, Radial Q e x → ∃ y, M x y ∧ ¬ SameRow Q x y
```

### [gr_local](ReturnGrowReturn.lean#L48)

Theorem

```lean
theorem gr_local (h : gr_base Q e o M) : ct_axis Q e o
```

### [gr_origin](ReturnGrowReturn.lean#L57)

Theorem

```lean
theorem gr_origin (h : gr_base Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) ∧ ∀ x, rb_still Q x ↔ x=o
```

### [gr_alternative](ReturnGrowReturn.lean#L67)

Theorem

```lean
theorem gr_alternative (h : gr_base Q e o M) :
    (∃ x, Radial Q e x ∧ M x x) ∨ ex_joint Q e o M
```

### [gr_base_of](ReturnGrowReturn.lean#L72)

Theorem

```lean
theorem gr_base_of (h : ex_joint Q e o M) : gr_base Q e o M
```

### [gr_outputs](ReturnGrowReturn.lean#L78)

Theorem

```lean
theorem gr_outputs (sym : ∀ x y, Q x y → Q y x) (p : Generation.Parallel Q M)
    (xy : M x y) (xz : M x z) : SameRow Q y z
```

### [gr_exact](ReturnGrowReturn.lean#L85)

Theorem

```lean
theorem gr_exact : gr_return Q e o M ↔ ex_joint Q e o M
```

### [gr_nostop](ReturnGrowReturn.lean#L98)

Theorem

```lean
theorem gr_nostop (h : gr_base Q e o M) :
    gr_return Q e o M ↔ ∀ x, Radial Q e x → ¬ M x x
```

### [gr_freeze](ReturnGrowReturn.lean#L103)

Theorem

```lean
theorem gr_freeze (h : gr_base Q e o M) :
    ¬ gr_return Q e o M ↔ ∃ x, Radial Q e x ∧ M x x
```

## ReturnGrowCount

### [gr_path](ReturnGrowCount.lean#L39)

Definition

```lean
def gr_path (M : X → X → Prop) (x : X) (n : Nat) (y : X) :=
  ∀ P : Nat → X → Prop, P 0 x →
    (∀ i u v, P i u → M u v → P (i+1) v) → P n y
```

### [gr_start](ReturnGrowCount.lean#L43)

Theorem

```lean
theorem gr_start (M : X → X → Prop) (x : X) : gr_path M x 0 x
```

### [gr_extend](ReturnGrowCount.lean#L46)

Theorem

```lean
theorem gr_extend (r : gr_path M x i' y) (s : M y z) : gr_path M x (i'+1) z
```

### [gr_total_path](ReturnGrowCount.lean#L49)

Theorem

```lean
theorem gr_total_path (h : gr_base Q e o M) (x : X) (n : Nat) : ∃ y, gr_path M x n y
```

### [gr_add_step](ReturnGrowCount.lean#L59)

Theorem

```lean
theorem gr_add_step (p : Spine Q e f o) (sep : ∀ a b, SameRow Q a b → a=b)
    (xa : IntrinsicSum Q x a y) (ey : IntrinsicSum Q e y z) (ae : Plus Q e f a e b) :
    IntrinsicSum Q x b z
```

### [gr_count](ReturnGrowCount.lean#L71)

Theorem

```lean
theorem gr_count (h : ex_joint Q e o M) (d : Bridge Q R G) (de : G e E)
    (p : Spine R E F O) (sep : ∀ i j, SameRow R i j → i=j)
    (path : gr_path M x i' y) (dx : G x u') (dy : G y v') :
    ∃ a, Numeral R E F i' a ∧ IntrinsicSum R u' a v'
```

## ReturnGrowTime

### [gr_time](ReturnGrowTime.lean#L39)

Theorem

```lean
theorem gr_time (p : Spine Q e f o) (anc : Anchor Q e) (sep : ∀ x y, SameRow Q x y → x=y)
    (na : Numeral Q e f n a) (mb : Numeral Q e f m b)
    (xa : IntrinsicSum Q x a y) (xb : IntrinsicSum Q x b z)
    (s : Same Q e y z) : n=m
```

### [gr_clock](ReturnGrowTime.lean#L54)

Theorem

```lean
theorem gr_clock (h : gr_return Q e o M)
    (p : gr_path M x n y) (q : gr_path M x m z) :
    (Same Q e y z ↔ n=m) ∧ (SameRow Q y z ↔ n=m)
```

### [gr_no_loop](ReturnGrowTime.lean#L77)

Theorem

```lean
theorem gr_no_loop (h : gr_return Q e o M) (r : gr_path M x (n+1) y) :
    ¬ Same Q e x y
```

## ReturnGrowRead

### [gr_read_time](ReturnGrowRead.lean#L39)

Theorem

```lean
theorem gr_read_time (h : gr_return Q e o M) (p : gr_path M x n y) :
    (∀ j z, gr_path M x j z → (sx_quiet Q e z ↔ j=n)) ∨
    ∃ t, Radial Q e t ∧ ∀ j z, gr_path M x j z → (Q z t ↔ j=n)
```

### [gr_difference](ReturnGrowRead.lean#L70)

Theorem

```lean
theorem gr_difference (h : gr_return Q e o M) (p : gr_path M x n y)
    (q : gr_path M x m z) (ne : n≠m) :
    ∃ t, Radial Q e t ∧ ((Q y t ∧ ¬ Q z t) ∨ (Q z t ∧ ¬ Q y t))
```

## ReturnGrowHistory

### [gr_past](ReturnGrowHistory.lean#L38)

Definition

```lean
def gr_past (Q M : X → X → Prop) (x : X) (n : Nat) (z : X) :=
  ∃ i y, i ≤ n ∧ gr_path M x i y ∧ SameRow Q y z
```

### [gr_keep](ReturnGrowHistory.lean#L41)

Theorem

```lean
theorem gr_keep (a : gr_past Q M x n y) (le : n ≤ m) : gr_past Q M x m y
```

### [gr_history](ReturnGrowHistory.lean#L45)

Theorem

```lean
theorem gr_history (h : gr_return Q e o M) (r : gr_path M x n y) :
    gr_past Q M x m y ↔ n ≤ m
```

### [gr_grows](ReturnGrowHistory.lean#L55)

Theorem

```lean
theorem gr_grows (h : gr_return Q e o M) (x : X) (n : Nat) :
    let S := gr_past Q M x n
    let T := gr_past Q M x (n+1)
    (∀ u, S u → T u) ∧
    (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
      (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
    ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
      ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z
```

### [gr_stuck](ReturnGrowHistory.lean#L83)

Theorem

```lean
theorem gr_stuck (b : gr_base Q e o M) (xx : M x x) (p : gr_path M x n y) : SameRow Q x y
```

### [gr_eventual](ReturnGrowHistory.lean#L92)

Theorem

```lean
theorem gr_eventual (b : gr_base Q e o M) :
    gr_return Q e o M ↔
      ∀ x, Radial Q e x → ∃ n z, gr_past Q M x (n+1) z ∧ ¬ gr_past Q M x n z
```

## ReturnGrowDilateAxis

### [gr_dilate_ray](ReturnGrowDilateAxis.lean#L38)

Theorem

```lean
theorem gr_dilate_ray (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) (b : X) :
    Radial Q a b ↔ Radial Q e b
```

### [gr_dilate_walk](ReturnGrowDilateAxis.lean#L52)

Theorem

```lean
theorem gr_dilate_walk (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (rb : Radial Q a b) :
    b=o ∨ ∃ H J S, sc_pair Q H J ∧ ge_walk Q a H S b ∧ S b ∧ ∀ x, S x → Radial Q b x
```

## ReturnGrowDilateUnit

### [gr_dilate_add](ReturnGrowDilateUnit.lean#L40)

Theorem

```lean
theorem gr_dilate_add (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : U y v) (zw : U z w) (sum : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w
```

### [gr_dilate_zero](ReturnGrowDilateUnit.lean#L55)

Theorem

```lean
theorem gr_dilate_zero (h : ex_joint Q e o M) (d : sc_pair Q U V) : U o o
```

### [gr_dilate_match](ReturnGrowDilateUnit.lean#L62)

Theorem

```lean
theorem gr_dilate_match (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (j : ex_joint Q a b N) : V e a
```

### [gr_dilate_bridge](ReturnGrowDilateUnit.lean#L81)

Theorem

```lean
theorem gr_dilate_bridge (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (va : V e a) : Bridge Q Q U
```

## ReturnGrowDilateShift

### [gr_dilate_shift](ReturnGrowDilateShift.lean#L40)

Theorem

```lean
theorem gr_dilate_shift (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    ex_shift Q a o (Chain (Reverse V) (Chain M U))
```

### [gr_dilate_change](ReturnGrowDilateShift.lean#L61)

Theorem

```lean
theorem gr_dilate_change (h : ex_joint Q e o M)
    (d : sc_pair Q U V) (ea : U e a) :
    a≠o ∧ ge_axis Q a o ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D)
```

## ReturnGrowDilateFixed

### [gr_dilate_two](ReturnGrowDilateFixed.lean#L39)

Theorem

```lean
theorem gr_dilate_two (st : Start Q e f o) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ V b a ∧ Plus Q e f e e b
```

### [gr_dilate_fixed](ReturnGrowDilateFixed.lean#L53)

Theorem

```lean
theorem gr_dilate_fixed (p : Spine Q e f o) (h : ex_joint Q e o M)
    (d : sc_pair Q U V) (ea : U e a) (ba : V b a) (ee : Plus Q e f e e b) :
    ∃ x, Radial Q a x ∧ Chain (Reverse V) (Chain M U) x x
```

## ReturnGrowDilateExact

### [gr_dilate_return](ReturnGrowDilateExact.lean#L39)

Theorem

```lean
theorem gr_dilate_return (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (g : Bridge Q Q U) : ex_joint Q a o (Chain (Reverse V) (Chain M U))
```

### [gr_dilate_exact](ReturnGrowDilateExact.lean#L52)

Theorem

```lean
theorem gr_dilate_exact (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    ((∃ b N, ex_joint Q a b N) ↔ V e a) ∧
    (V e a ↔ Bridge Q Q U) ∧
    (V e a ↔ ∀ x y z, U x y → V x z → SameRow Q y z) ∧
    (V e a ↔ ex_joint Q a o (Chain (Reverse V) (Chain M U))) ∧
    (V e a → ∀ sign, ir_carry U (Dual Q e sign) (Dual Q a sign))
```

### [gr_dilate_norm](ReturnGrowDilateExact.lean#L78)

Theorem

```lean
theorem gr_dilate_norm (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) : (∃ i N, ex_joint Q a i N) ↔ b=e
```

## ReturnGrowDilateLift

### [gr_dilate_lift](ReturnGrowDilateLift.lean#L39)

Theorem

```lean
theorem gr_dilate_lift (h : ex_joint Q e o M) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ V b a ∧
      Projective.plus Q e e e b ∧ b≠e ∧
      ∃ x, Radial Q a x ∧ Chain (Reverse V) (Chain M U) x x
```

### [gr_dilate_unrestricted](ReturnGrowDilateLift.lean#L70)

Theorem

```lean
theorem gr_dilate_unrestricted (h : ex_joint Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ ex_shift Q a o N ∧ ge_axis Q a o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D) ∧
      (∃ x, Radial Q a x ∧ N x x) ∧ ¬ tr_step Q a o N ∧ ¬ ∃ i T, ex_joint Q a i T
```

## ReturnGrowDilateOrbit

### [gr_dilate_axis_orbit](ReturnGrowDilateOrbit.lean#L37)

Theorem

```lean
theorem gr_dilate_axis_orbit (h : ex_joint Q e o M) (r : Radial Q e a) :
    (∃ b N, ex_joint Q a b N) ↔ ∃ U, sc_pair Q U U ∧ U e a
```

### [gr_dilate_post](ReturnGrowDilateOrbit.lean#L53)

Theorem

```lean
theorem gr_dilate_post {D : Y → Y → Prop} (g : Bridge Q R G) (d : Bridge R R D) :
    Bridge Q R (fun x t => ∃ y, G x y ∧ D y t)
```

### [gr_dilate_align](ReturnGrowDilateOrbit.lean#L72)

Theorem

```lean
theorem gr_dilate_align (h : ex_joint Q e o M) (j : ex_joint R E O N')
    (g : Bridge Q R G) {v : Y} (ev : G e v) :
    ∃ D, Bridge R R D ∧ D v E
```

### [gr_dilate_orbit](ReturnGrowDilateOrbit.lean#L94)

Theorem

```lean
theorem gr_dilate_orbit (h : ex_joint Q e o M) (a : X) :
    (∃ b N, ex_joint Q a b N) ↔ DistinctAxis Q a ∧ ∃ D, Bridge Q Q D ∧ D e a
```

## ReturnGrowDilateCarry

### [gr_dilate_carry](ReturnGrowDilateCarry.lean#L42)

Theorem

```lean
theorem gr_dilate_carry (h : ex_joint Q e o M) (j : ex_joint R E O N')
    (g : Bridge Q R G) :
    ∃ D, Bridge R R D ∧
      let H := fun x t => ∃ y, G x y ∧ D y t
      Bridge Q R H ∧ H e E ∧ H o O ∧ ir_carry_ops H Q R e E ∧
      (∀ sign, ir_carry H (Dual Q e sign) (Dual R E sign) ∧
        ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
        ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign)) ∧
      (∀ x y i k l, H x i → H y k → M x y → N' i l → SameRow R k l) ∧
      (∀ x y i k, H x i → H y k → Radial Q e x → (M x y ↔ N' i k))
```

### [gr_dilate_unique](ReturnGrowDilateCarry.lean#L73)

Theorem

```lean
theorem gr_dilate_unique (h : ex_joint Q e o M) (j : ex_joint R E O N') :
    (∃ G, Bridge Q R G) ↔
    ∃ G, Bridge Q R G ∧ G e E ∧ G o O ∧ ∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)
```

## ReturnGrowDilateModel

### [gr_dilate_witness](ReturnGrowDilateModel.lean#L37)

Theorem

```lean
theorem gr_dilate_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ Thin Q ∧ ex_joint Q e o M ∧
      ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ ex_shift Q a o N ∧ ge_axis Q a o ∧
        (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D) ∧
        (∃ x, Radial Q a x ∧ N x x) ∧ ¬ tr_step Q a o N ∧ ¬ ∃ i T, ex_joint Q a i T
```

### [gr_dilate_model](ReturnGrowDilateModel.lean#L47)

Theorem

```lean
theorem gr_dilate_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ e≠o ∧ ge_axis Q e o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ∧
      ∃ x, M x x
```

## ReturnGrowSelection

### [gr_unmarked](ReturnGrowSelection.lean#L42)

Theorem

```lean
theorem gr_unmarked : (∃ e o M, gr_return Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [gr_tables](ReturnGrowSelection.lean#L49)

Theorem

```lean
theorem gr_tables (h : ir_table K) (k : ir_table L') :
    (∃ G, Bridge (Links K) (Links L') G) ↔
    ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K L'
```

## ReturnGrowScale

### [gr_scaled](ReturnGrowScale.lean#L38)

Theorem

```lean
theorem gr_scaled (g : gr_return Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    gr_base Q a o (Chain (Reverse V) (Chain M U))
```

### [gr_scale](ReturnGrowScale.lean#L53)

Theorem

```lean
theorem gr_scale (g : gr_return Q e o M) (d : sc_pair Q U V) (ea : U e a) (ba : V b a) :
    let N := Chain (Reverse V) (Chain M U)
    (b=e ↔ ∀ x, Radial Q a x → ∃ n z, gr_past Q N x (n+1) z ∧ ¬ gr_past Q N x n z) ∧
    (b≠e ↔ ∃ x, Radial Q a x ∧ N x x) ∧
    (b=e ↔ Bridge Q Q U) ∧
    (b=e ↔ ∃ i T, gr_return Q a i T) ∧
    (b=e ∨ ∃ x, Radial Q a x ∧ N x x)
```

### [gr_trap](ReturnGrowScale.lean#L75)

Theorem

```lean
theorem gr_trap (g : gr_return Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ gr_base Q a o N ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T
```

## ReturnGrowAlign

### [gr_next](ReturnGrowAlign.lean#L41)

Theorem

```lean
theorem gr_next (h : gr_base Q e o M) (s : SameRow Q x y) (xu : M x u) (yv : M y v) :
    SameRow Q u v
```

### [gr_path_to](ReturnGrowAlign.lean#L50)

Theorem

```lean
theorem gr_path_to (g : gr_return Q e o M) (h : gr_return R E O N') (d : Bridge Q R G)
    (de : G e E) (dx : G x u') (dy : G y v') (r : gr_path M x n y) :
    ∃ w, gr_path N' u' n w ∧ SameRow R w v'
```

### [gr_past_to](ReturnGrowAlign.lean#L64)

Theorem

```lean
theorem gr_past_to (g : gr_return Q e o M) (h : gr_return R E O N') (d : Bridge Q R G)
    (de : G e E) (dx : G x u') (dy : G y v') (r : gr_past Q M x n y) : gr_past R N' u' n v'
```

### [gr_select](ReturnGrowAlign.lean#L73)

Theorem

```lean
theorem gr_select (g : gr_return Q e o M) (h : gr_return R E O N')
    (d : Bridge Q R G) :
    ∃ H, Bridge Q R H ∧ H e E ∧ H o O ∧
      ir_carry_ops H Q R e E ∧
      (∀ sign, ir_carry H (Dual Q e sign) (Dual R E sign) ∧
        ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
        ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign)) ∧
      (∀ x y u v, H x u → H y v → Radial Q e x → (M x y ↔ N' u v)) ∧
      (∀ x y u v n, H x u → H y v → (gr_past Q M x n y ↔ gr_past R N' u n v))
```

## ReturnGrowRecord

### [gr_record](ReturnGrowRecord.lean#L38)

Theorem

```lean
theorem gr_record (h : gr_return Q e o M) (n : Nat) :
    let K := Dual Q e true
    fold_record K n
      (gr_return Q e o M ∧ ex_joint Q e o M ∧ tr_mark Q e o M ∧
       (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
       (∀ x y z i j, gr_path M x i y → gr_path M x j z → (Same Q e y z ↔ i=j)) ∧
       (∀ x i, ∃ y, gr_past Q M x (i+1) y ∧ ¬ gr_past Q M x i y) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
         gr_return R a b N ↔ ex_joint R a b N) ∧
       (∀ (Y : Type) (L : Y → Y → Y → Prop), ir_table L →
         ((∃ G, Bridge (Links K) (Links L) G) ↔
          ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K L)) ∧
       (∀ j P, fold_record K j P ↔ P))
```

### [gr_table](ReturnGrowRecord.lean#L63)

Theorem

```lean
theorem gr_table (h : ir_table K) :
    ∃ e o M, gr_return (Links K) e o M ∧ Agree K (Dual (Links K) e true) ∧
      (∀ x n, ∃ z, gr_past (Links K) M x (n+1) z ∧ ¬ gr_past (Links K) M x n z) ∧
      (∀ n, fold_record K n (gr_return (Links K) e o M))
```

## ReturnGrowExample

### [gr_opposite](ReturnGrowExample.lean#L38)

Theorem

```lean
theorem gr_opposite :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N D : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ gr_return Q e o M ∧ gr_return Q a o N ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false) ∧
      Bridge Q Q D ∧ D e a ∧ D o o ∧ ir_carry_ops D Q Q e a ∧
      (∀ sign, ir_carry D (Dual Q e sign) (Dual Q a sign)) ∧
      ∀ x y u v n, D x u → D y v → (gr_past Q M x n y ↔ gr_past Q N u n v)
```

### [gr_duplicate](ReturnGrowExample.lean#L54)

Theorem

```lean
theorem gr_duplicate :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N : X → X → Prop),
      ¬ Thin Q ∧ gr_return Q e o M ∧ gr_base Q a o N ∧
      (∀ x n, ∃ y, gr_past Q M x (n+1) y ∧ ¬ gr_past Q M x n y) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T
```
