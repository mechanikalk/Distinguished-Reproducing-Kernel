# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [exc-audit.json](exc-audit.json).

## ReturnExcOrbit

### [ex_cover_axis](ReturnExcOrbit.lean#L37)

Theorem

```lean
theorem ex_cover_axis (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (al : Aligned Q e x) : ∃ P R, sc_pair Q P R ∧ P e x
```

### [ex_orbit](ReturnExcOrbit.lean#L46)

Theorem

```lean
theorem ex_orbit (_sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (al : Aligned Q x y) : ∃ P R, sc_pair Q P R ∧ P x y
```

### [ex_reverse](ReturnExcOrbit.lean#L58)

Theorem

```lean
theorem ex_reverse (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : sx_quiet Q x y) : sx_quiet Q y x
```

### [ex_live](ReturnExcOrbit.lean#L69)

Theorem

```lean
theorem ex_live (ne : ¬ Origin Q e)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (x : X) :
    ¬ Origin Q x
```

### [ex_self](ReturnExcOrbit.lean#L77)

Theorem

```lean
theorem ex_self (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (self : sx_quiet Q e e) (x : X) : sx_quiet Q x x
```

## ReturnExcProjection

### [ex_shift](ReturnExcProjection.lean#L37)

Definition

```lean
def ex_shift (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### [ex_shift_of](ReturnExcProjection.lean#L41)

Theorem

```lean
theorem ex_shift_of (s : tr_step Q e o M) : ex_shift Q e o M
```

### [ex_live_e](ReturnExcProjection.lean#L44)

Theorem

```lean
theorem ex_live_e (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M) : ¬ Origin Q e
```

### [ex_contact_of](ReturnExcProjection.lean#L52)

Theorem

```lean
theorem ex_contact_of (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (quiet : sx_quiet Q e f) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y)
```

### [ex_contact](ReturnExcProjection.lean#L65)

Theorem

```lean
theorem ex_contact (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y)
```

### [ex_decide](ReturnExcProjection.lean#L71)

Theorem

```lean
theorem ex_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y
```

### [ex_intersect](ReturnExcProjection.lean#L79)

Theorem

```lean
theorem ex_intersect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False
```

## ReturnExcPaths

### [ex_transitive](ReturnExcPaths.lean#L36)

Theorem

```lean
theorem ex_transitive (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (yz : Aligned Q y z) : Aligned Q x z
```

### [ex_along](ReturnExcPaths.lean#L43)

Theorem

```lean
theorem ex_along (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (kx : sx_quiet Q k x) : sx_quiet Q k y
```

### [ex_two](ReturnExcPaths.lean#L54)

Theorem

```lean
theorem ex_two (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ne : ¬ Origin Q e) (ret : sx_return Q e)
    (ey : sx_quiet Q e y) (ky : sx_quiet Q k y) : Aligned Q e k
```

## ReturnExcBound

### [ex_bridge](ReturnExcBound.lean#L36)

Theorem

```lean
theorem ex_bridge (sym : ∀ x y, Q x y → Q y x) (d : Bridge Q Q D) :
    ∃ T, Bridge Q Q T ∧ ∀ x y z, D x y → SameRow Q y z → T x z
```

### [ex_quiet_image](ReturnExcBound.lean#L48)

Theorem

```lean
theorem ex_quiet_image (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ret : sx_return Q e) :
    ∃ D f, Bridge Q Q D ∧ D e f ∧ sx_quiet Q e f
```

### [ex_quiet_bound](ReturnExcBound.lean#L71)

Theorem

```lean
theorem ex_quiet_bound (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (ret : sx_return Q e) (d : Bridge Q Q D) (ef : D e f) (q : sx_quiet Q e f) :
    ∃ T, Bridge Q Q T ∧ ∀ x, sx_quiet Q e x → ∃ y, T x y ∧ (y=e ∨ y=o)
```

### [ex_three](ReturnExcBound.lean#L93)

Theorem

```lean
theorem ex_three (d : Bridge Q Q D) (xa : D x a) (yb : D y b) (zc : D z c)
    (aa : a=e ∨ a=o) (bb : b=e ∨ b=o) (cc : c=e ∨ c=o) :
    SameRow Q x y ∨ SameRow Q x z ∨ SameRow Q y z
```

## ReturnExcMoving

### [ex_moving](ReturnExcMoving.lean#L39)

Theorem

```lean
theorem ex_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o
```

## ReturnExcLayer

### [ex_layer](ReturnExcLayer.lean#L38)

Theorem

```lean
theorem ex_layer (sym : ∀ x y, Q x y → Q y x) {S : X → Prop}
    (r : sx_layer Q e S) (m : sc_pair Q M N) (xy : M x y) (sx : S x) : S y
```

### [ex_angular](ReturnExcLayer.lean#L47)

Theorem

```lean
theorem ex_angular (sym : ∀ x y, Q x y → Q y x)
    (loc : ge_axis Q e o) (r : Radial Q e t) (no : t≠o) : sx_return Q e
```

### [ex_angular_of](ReturnExcLayer.lean#L60)

Theorem

```lean
theorem ex_angular_of (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (loc : ge_axis Q e o) : ct_axis Q e o
```

## ReturnExcCoverage

### [ex_no_cover](ReturnExcCoverage.lean#L39)

Theorem

```lean
theorem ex_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a
```

### [ex_exception](ReturnExcCoverage.lean#L65)

Theorem

```lean
theorem ex_exception (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o
```

## ReturnExcNeighbors

### [ex_few](ReturnExcNeighbors.lean#L38)

Definition

```lean
def ex_few (Q : X → X → Prop) (A : X → Prop) :=
  ∀ x y z, A x → A y → A z → SameRow Q x y ∨ SameRow Q x z ∨ SameRow Q y z
```

### [ex_pull](ReturnExcNeighbors.lean#L41)

Theorem

```lean
theorem ex_pull (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M)
    {A B : X → Prop} (few : ex_few Q B) (go : ∀ x y, M x y → A x → B y) :
    ex_few Q A
```

### [ex_neighbors](ReturnExcNeighbors.lean#L57)

Theorem

```lean
theorem ex_neighbors (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o) (ret : sx_return Q e)
    (d : Bridge Q Q D) (ef : D e f) (q : sx_quiet Q e f) (ee : Q e e)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) :
    ex_few Q (Q e) ∧ (Q o o → ex_few Q (Q o))
```

## ReturnExcStationary

### [ex_excess](ReturnExcStationary.lean#L39)

Theorem

```lean
theorem ex_excess (sym : ∀ x y, Q x y → Q y x)
    (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ee : Q e e) (ff : Q f f) (q : sx_quiet Q e f)
    (few : ex_few Q (Q e)) (second : Q o o → ex_few Q (Q o)) : False
```

### [ex_not_still](ReturnExcStationary.lean#L88)

Theorem

```lean
theorem ex_not_still (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : ¬ rb_still Q e
```

## ReturnExcIsolation

### [ex_origin](ReturnExcIsolation.lean#L40)

Theorem

```lean
theorem ex_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Origin Q o
```

### [ex_classify](ReturnExcIsolation.lean#L48)

Theorem

```lean
theorem ex_classify (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)
```

### [ex_stationary](ReturnExcIsolation.lean#L69)

Theorem

```lean
theorem ex_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (x : X) :
    rb_still Q x ↔ x=o
```

## ReturnExcPlane

### [ex_plane](ReturnExcPlane.lean#L38)

Definition

```lean
def ex_plane (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ tr_step Q e o M ∧ ct_axis Q e o ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
```

### [ex_plane_zero](ReturnExcPlane.lean#L42)

Theorem

```lean
theorem ex_plane_zero (g : ex_plane Q e o M) : Origin Q o
```

### [ex_plane_spine](ReturnExcPlane.lean#L49)

Theorem

```lean
theorem ex_plane_spine (g : ex_plane Q e o M) : ∃ f, Spine Q e f o ∧ Anchor Q e
```

### [ex_plane_iff](ReturnExcPlane.lean#L69)

Theorem

```lean
theorem ex_plane_iff : ex_plane Q e o M ↔ tr_plane Q e o M
```

### [ex_order](ReturnExcPlane.lean#L79)

Theorem

```lean
theorem ex_order : tr_chart Q e o M ↔
    ex_plane Q e o M ∧ ∀ D T, sc_pair Q D T → ge_cross Q e D T
```

### [ex_select](ReturnExcPlane.lean#L85)

Theorem

```lean
theorem ex_select (g : ex_plane Q e o M)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K → WholeComparison K ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e)
```

## ReturnExcReturn

### [ex_joint](ReturnExcReturn.lean#L39)

Definition

```lean
def ex_joint (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ tr_step Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D)
```

### [ex_projections](ReturnExcReturn.lean#L43)

Theorem

```lean
theorem ex_projections (h : ex_joint Q e o M) :
    Origin Q o ∧ (∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)) ∧
    (∀ x, rb_still Q x ↔ x=o) ∧ e≠o ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    ∃ a, M a o ∧ Q a e
```

### [ex_reconstruct](ReturnExcReturn.lean#L60)

Theorem

```lean
theorem ex_reconstruct (h : ex_joint Q e o M) : ir_base Q e o ∧ sc_cycle Q e o
```

### [ex_calibration](ReturnExcReturn.lean#L74)

Theorem

```lean
theorem ex_calibration (h : ex_joint Q e o M) : tr_mark Q e o M
```

### [ex_exact](ReturnExcReturn.lean#L79)

Theorem

```lean
theorem ex_exact : ex_joint Q e o M ↔ tr_joint Q e o M
```

### [ex_marked](ReturnExcReturn.lean#L82)

Theorem

```lean
theorem ex_marked : (∃ M, ex_joint Q e o M) ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [ex_unmarked](ReturnExcReturn.lean#L85)

Theorem

```lean
theorem ex_unmarked : (∃ e o M, ex_joint Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

## ReturnExcBridge

### [ex_push_step](ReturnExcBridge.lean#L40)

Theorem

```lean
theorem ex_push_step (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (s : DistinctAxis R E) (m : tr_step Q e o M) : tr_step R E O (ir_push G M)
```

### [ex_transport](ReturnExcBridge.lean#L54)

Theorem

```lean
theorem ex_transport (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (do' : G o O) (s : DistinctAxis R E) :
    ex_joint R E O (ir_push G M)
```

### [ex_present](ReturnExcBridge.lean#L63)

Theorem

```lean
theorem ex_present (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (do' : G o O) (sep : ∀ i j, SameRow R i j → i=j) :
    tr_chart R E O (ir_push G M)
```

### [ex_labels](ReturnExcBridge.lean#L69)

Theorem

```lean
theorem ex_labels (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (s : DistinctAxis R E) (sign : Bool) :
    ir_carry G (Dual Q e sign) (Dual R E sign)
```

## ReturnExcArithmetic

### [ex_add](ReturnExcArithmetic.lean#L38)

Theorem

```lean
theorem ex_add (h : ex_joint Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y
```

### [ex_free](ReturnExcArithmetic.lean#L56)

Theorem

```lean
theorem ex_free (h : ex_joint Q e o M) (xy : M x y) : ¬ SameRow Q x y
```

### [ex_successor](ReturnExcArithmetic.lean#L65)

Theorem

```lean
theorem ex_successor (h : ex_joint Q e o M) (rx : Radial Q e x) :
    M x y ↔ Projective.plus Q e e x y
```

## ReturnExcCompare

### [ex_compare](ReturnExcCompare.lean#L43)

Theorem

```lean
theorem ex_compare (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (d : Bridge Q R G) (xu : G x u') (yw : G y w') (xy : M x y) (uv : N' u' v') :
    (SameRow R w' v' ↔ G e E) ∧
    ∀ sign, SameRow R w' v' ↔ ir_carry G (Dual Q e sign) (Dual R E sign)
```

## ReturnExcTruth

### [ex_truth](ReturnExcTruth.lean#L40)

Theorem

```lean
theorem ex_truth (h : ex_joint Q e o M) (t x : X) :
    (Projective.bit Q e x ↔ x=o ∨ x=e) ∧
    (Projective.spread Q e true t t x ↔ x=e)
```

### [ex_shared_bit](ReturnExcTruth.lean#L63)

Theorem

```lean
theorem ex_shared_bit (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    G e E ↔ ∃ x y, G x y ∧ ¬ Origin Q x ∧ Projective.bit Q e x ∧ Projective.bit R E y
```

### [ex_shared_spread](ReturnExcTruth.lean#L75)

Theorem

```lean
theorem ex_shared_spread (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (a : X) (b : Y) :
    G e E ↔ ∃ x y, G x y ∧ Projective.spread Q e true a a x ∧
      Projective.spread R E true b b y
```

### [ex_operations](ReturnExcTruth.lean#L87)

Theorem

```lean
theorem ex_operations (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    (G e E ↔ ir_carry G (Projective.times Q e) (Projective.times R E)) ∧
    (G e E ↔ ir_carry_ops G Q R e E)
```

## ReturnExcGates

### [ex_gates](ReturnExcGates.lean#L44)

Theorem

```lean
theorem ex_gates (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    (G e E ↔ ir_carry G (Projective.both Q e) (Projective.both R E)) ∧
    (G e E ↔ ir_carry G (Projective.either Q e) (Projective.either R E))
```

### [ex_tests](ReturnExcGates.lean#L62)

Theorem

```lean
theorem ex_tests (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (d : Bridge Q R G) (xu : G x u') (yw : G y w') (xy : M x y) (uv : N' u' v') :
    let P := SameRow R w' v'
    (P ↔ G e E) ∧
    (∀ sign, P ↔ ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
    (∀ a b, P ↔ ∃ i j, G i j ∧ Projective.spread Q e true a a i ∧
      Projective.spread R E true b b j) ∧
    (P ↔ ir_carry G (Projective.times Q e) (Projective.times R E)) ∧
    (P ↔ ir_carry G (Projective.both Q e) (Projective.both R E)) ∧
    (P ↔ ir_carry G (Projective.either Q e) (Projective.either R E)) ∧
    (P ↔ ir_carry_ops G Q R e E) ∧
    (P → ∀ sign,
      ir_carry G (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
      ir_carry G (Projective.spread Q e sign) (Projective.spread R E sign))
```

## ReturnExcRecord

### [ex_recorded](ReturnExcRecord.lean#L39)

Theorem

```lean
theorem ex_recorded (h : ex_joint Q e o M) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    fold_record K n (ex_joint Q e o M ∧ tr_mark Q e o M ∧
      (∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)) ∧
      (∀ x, rb_still Q x ↔ x=o) ∧
      (∀ x y, IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y) ∧
      (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      Equivalent Q (Links K) ∧ ir_table K ∧ Agree (Seed.Rebuild K) K ∧
      Agree (ReadQ K) (Projective.quadrance Q e true) ∧
      Agree (ReadS K) (Projective.spread Q e true) ∧
      (∀ sign x y q t, Measure Q e sign x y q t ↔ Projective.metric Q e sign x y q t) ∧
      (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
      (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
      (∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z) ∧
      (∀ j : Nat, ∀ P : Prop, fold_record K j P ↔ P))
```

### [ex_rules](ReturnExcRecord.lean#L67)

Theorem

```lean
theorem ex_rules (h : ex_joint Q e o M) (n : Nat) :
    fold_record (Dual Q e true) n
      ((∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_joint R a b N ↔ tr_joint R a b N) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_plane R a b N ↔ tr_plane R a b N) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_joint R a b N → Origin R b ∧
          ∀ x y, Radial R a x → (N x y ↔ Projective.plus R a a x y)))
```

## ReturnExcModels

### [ex_duplicate_model](ReturnExcModels.lean#L39)

Theorem

```lean
theorem ex_duplicate_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      ex_joint Q e o M ∧ ¬ Thin Q ∧
      (¬ ∃ B, Equivalent Q (Links B) ∧ cl_datum B) ∧
      (∀ x, Origin Q x ↔ x=o) ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧ ir_table (Dual Q e true)
```

### [ex_two_choices](ReturnExcModels.lean#L60)

Theorem

```lean
theorem ex_two_choices :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ex_joint Q e o M ∧ ex_joint Q a o N ∧
      (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false)
```

### [ex_cycle_gap](ReturnExcModels.lean#L69)

Theorem

```lean
theorem ex_cycle_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      ex_plane Q e o M ∧ (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
      ¬ ∃ a b N, ex_joint Q a b N
```
