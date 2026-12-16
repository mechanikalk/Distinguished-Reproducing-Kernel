# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [local-audit.json](local-audit.json).

## ReturnLocalBase

### [lm_pair](ReturnLocalBase.lean#L49)

Definition

```lean
def lm_pair (Q M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v}, M x u → N y v →
    ∀ A B, sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)
```

### [lm_moves](ReturnLocalBase.lean#L53)

Definition

```lean
def lm_moves (Q M : X → X → Prop) := ∃ x y, M x y ∧ ¬ Aligned Q x y
```

### [lm_bound](ReturnLocalBase.lean#L56)

Definition

```lean
def lm_bound (Q : X → X → Prop) (e : X) :=
  ∀ M N, lm_pair Q M N → pj_fixes Q M e → lm_moves Q M →
    ∀ x y, pj_fixes Q M x → pj_fixes Q M y →
      ¬ Aligned Q e x → ¬ Aligned Q e y → Aligned Q x y
```

### [lm_mobile](ReturnLocalBase.lean#L62)

Definition

```lean
def lm_mobile (Q : X → X → Prop) (e : X) :=
  ∀ M N, lm_pair Q M N → ¬ pj_fixes Q M e → dr_invariant Q M
```

### [lm_support](ReturnLocalBase.lean#L65)

Definition

```lean
def lm_support (Q : X → X → Prop) (e : X) :=
  ∃ M N, lm_pair Q M N ∧ pj_fixes Q M e ∧ lm_moves Q M ∧
    ∀ x, sx_quiet Q e x → pj_fixes Q M x
```

### [lm_base](ReturnLocalBase.lean#L69)

Definition

```lean
def lm_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, tr_step Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

### [lm_law](ReturnLocalBase.lean#L73)

Definition

```lean
def lm_law (Q : X → X → Prop) (e o : X) :=
  lm_base Q e o ∧ lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e
```

### [lm_turn](ReturnLocalBase.lean#L76)

Theorem

```lean
theorem lm_turn : lm_pair Q M M ↔ sc_turn Q M
```

## ReturnLocalQuiet

### [lm_axes](ReturnLocalQuiet.lean#L47)

Theorem

```lean
theorem lm_axes (g : lm_base Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [lm_axis_distinct](ReturnLocalQuiet.lean#L58)

Theorem

```lean
theorem lm_axis_distinct (g : lm_base Q e o) : DistinctAxis Q e
```

### [lm_quiet_split](ReturnLocalQuiet.lean#L72)

Theorem

```lean
theorem lm_quiet_split (g : lm_base Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x
```

### [lm_quiet_away](ReturnLocalQuiet.lean#L83)

Theorem

```lean
theorem lm_quiet_away (g : lm_base Q e o) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x
```

### [lm_quiet_line](ReturnLocalQuiet.lean#L94)

Theorem

```lean
theorem lm_quiet_line (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y
```

### [lm_quiet_path](ReturnLocalQuiet.lean#L106)

Theorem

```lean
theorem lm_quiet_path (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e)
    (ny : ¬ Origin Q y) (yx : sx_quiet Q y x) (yz : sx_quiet Q y z) :
    Aligned Q x z
```

### [lm_return](ReturnLocalQuiet.lean#L125)

Theorem

```lean
theorem lm_return (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    sx_return Q e
```

## ReturnLocalPivot

### [lm_support_of](ReturnLocalPivot.lean#L47)

Theorem

```lean
theorem lm_support_of (_p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (s : pj_support Q e) :
    lm_support Q e
```

### [lm_mobile_iff](ReturnLocalPivot.lean#L55)

Theorem

```lean
theorem lm_mobile_iff (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) : lm_mobile Q e ↔ pj_one Q
```

### [lm_pivot_of_bound](ReturnLocalPivot.lean#L67)

Theorem

```lean
theorem lm_pivot_of_bound (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : pj_bound Q) : lm_bound Q e
```

### [lm_pivot_three](ReturnLocalPivot.lean#L80)

Theorem

```lean
theorem lm_pivot_three (p : Spine Q e f o) (h : lm_bound Q e)
    (g : lm_pair Q M N) (ex : ¬ Aligned Q e x) (ey : ¬ Aligned Q e y)
    (xy : ¬ Aligned Q x y) (fe : pj_fixes Q M e) (fx : pj_fixes Q M x)
    (fy : pj_fixes Q M y) (w : X) (nw : ¬ Origin Q w) : pj_fixes Q M w
```

### [lm_pivot_right](ReturnLocalPivot.lean#L91)

Theorem

```lean
theorem lm_pivot_right (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : lm_bound Q e)
    (ra : Radial Q e a) (na : ¬ Origin Q a) : ∀ w, ¬ Origin Q w → pj_fixes Q (RightScale Q e f a) w
```

### [lm_pivot_commutative](ReturnLocalPivot.lean#L116)

Theorem

```lean
theorem lm_pivot_commutative (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : lm_bound Q e) : Abelian Q e f
```

### [lm_bound_iff](ReturnLocalPivot.lean#L135)

Theorem

```lean
theorem lm_bound_iff (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) : lm_bound Q e ↔ pj_bound Q
```

## ReturnLocalProbe

### [lm_dilate](ReturnLocalProbe.lean#L47)

Theorem

```lean
theorem lm_dilate (p : Spine Q e f o) (m : sc_pair Q M N) :
    Dilation Q (fun x y => Radial Q x y ∧ SaturateRows Q M x y)
```

### [lm_hits](ReturnLocalProbe.lean#L57)

Theorem

```lean
theorem lm_hits (p : Spine Q e f o) (m : sc_pair Q M N) :
    ProbeHit Q M x y ↔
      ProbeHit Q (fun a b => Radial Q a b ∧ SaturateRows Q M a b) x y
```

### [lm_pick](ReturnLocalProbe.lean#L67)

Theorem

```lean
theorem lm_pick (p : Spine Q e f o) (ax : pj_axis Q e o)
    (dil : Dilation Q D) (old : ProbeHit Q D x y) :
    ∃ M N, sc_pair Q M N ∧ ∀ a b, ProbeHit Q M a b ↔ ProbeHit Q D a b
```

### [lm_tests](ReturnLocalProbe.lean#L83)

Theorem

```lean
theorem lm_tests (p : Spine Q e f o) (ax : pj_axis Q e o) :
    (∀ A B, sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)) ↔
      SameProbes Q x y u v
```

### [lm_motion](ReturnLocalProbe.lean#L98)

Theorem

```lean
theorem lm_motion (p : Spine Q e f o) (ax : pj_axis Q e o) :
    lm_pair Q M N ↔ pj_pair Q M N
```

## ReturnLocalCarry

### [lm_push_pair](ReturnLocalCarry.lean#L48)

Theorem

```lean
theorem lm_push_pair (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (p : lm_pair Q M N) :
    lm_pair R (ir_push T M) (ir_push T N)
```

### [lm_carry_aligned](ReturnLocalCarry.lean#L57)

Theorem

```lean
theorem lm_carry_aligned (p : lm_pair Q M N) (mx : M x u) (fix : pj_fixes Q M x) :
    Aligned Q x u
```

### [lm_carry_fix](ReturnLocalCarry.lean#L67)

Theorem

```lean
theorem lm_carry_fix (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (p : lm_pair Q M N)
    (xx : T x x') : pj_fixes Q M x ↔ pj_fixes R (ir_push T M) x'
```

### [lm_carry_moves](ReturnLocalCarry.lean#L75)

Theorem

```lean
theorem lm_carry_moves (d : Bridge Q R T) (p : lm_moves Q M) : lm_moves R (ir_push T M)
```

### [lm_carry_support](ReturnLocalCarry.lean#L81)

Theorem

```lean
theorem lm_carry_support (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_support Q e) : lm_support R E
```

### [lm_support_map](ReturnLocalCarry.lean#L89)

Theorem

```lean
theorem lm_support_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_support Q e ↔ lm_support R E
```

### [lm_carry_bound](ReturnLocalCarry.lean#L93)

Theorem

```lean
theorem lm_carry_bound (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_bound Q e) : lm_bound R E
```

### [lm_bound_map](ReturnLocalCarry.lean#L105)

Theorem

```lean
theorem lm_bound_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_bound Q e ↔ lm_bound R E
```

### [lm_carry_mobile](ReturnLocalCarry.lean#L109)

Theorem

```lean
theorem lm_carry_mobile (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_mobile Q e) : lm_mobile R E
```

### [lm_mobile_map](ReturnLocalCarry.lean#L117)

Theorem

```lean
theorem lm_mobile_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_mobile Q e ↔ lm_mobile R E
```

### [lm_carry_axis](ReturnLocalCarry.lean#L122)

Theorem

```lean
theorem lm_carry_axis (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (a : pj_axis Q e o) : pj_axis R E O
```

### [lm_carry_step](ReturnLocalCarry.lean#L131)

Theorem

```lean
theorem lm_carry_step (d : Bridge Q R T) (ee : T e E) (oo : T o O) (m : tr_step Q e o M) :
    tr_step R E O (ir_push T M)
```

### [lm_carry_base](ReturnLocalCarry.lean#L145)

Theorem

```lean
theorem lm_carry_base (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (h : lm_base Q e o) : lm_base R E O
```

### [lm_carry_law](ReturnLocalCarry.lean#L151)

Theorem

```lean
theorem lm_carry_law (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (h : lm_law Q e o) : lm_law R E O
```

## ReturnLocalCarryOrigin

### [lm_anchored](ReturnLocalCarryOrigin.lean#L50)

Definition

```lean
def lm_anchored (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ (∃ M, tr_step Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

### [lm_anchor_all](ReturnLocalCarryOrigin.lean#L55)

Theorem

```lean
theorem lm_anchor_all (g : lm_anchored Q e o) (x : X) : Aligned Q x o
```

### [lm_anchor_row](ReturnLocalCarryOrigin.lean#L72)

Theorem

```lean
theorem lm_anchor_row (g : lm_anchored Q e o) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o
```

### [lm_anchor_neighbors](ReturnLocalCarryOrigin.lean#L78)

Theorem

```lean
theorem lm_anchor_neighbors (sy : ∀ x y, Q x y → Q y x) (p : sc_pair Q M N) (ea : M e a)
    (pin : ∀ i j, Q e i → Q e j → SameRow Q i j) :
    ∀ x y, Q a x → Q a y → SameRow Q x y
```

### [lm_anchor_rich](ReturnLocalCarryOrigin.lean#L90)

Theorem

```lean
theorem lm_anchor_rich (g : lm_anchored Q e o) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y)
```

### [lm_anchor_off](ReturnLocalCarryOrigin.lean#L114)

Theorem

```lean
theorem lm_anchor_off (g : lm_anchored Q e o) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a
```

### [lm_anchor_loop](ReturnLocalCarryOrigin.lean#L124)

Theorem

```lean
theorem lm_anchor_loop (g : lm_anchored Q e o) : ¬ Q o o
```

### [lm_anchor_origin](ReturnLocalCarryOrigin.lean#L145)

Theorem

```lean
theorem lm_anchor_origin (g : lm_anchored Q e o) : Origin Q o
```

### [lm_anchor_iff](ReturnLocalCarryOrigin.lean#L153)

Theorem

```lean
theorem lm_anchor_iff : lm_anchored Q e o ↔ lm_base Q e o
```

### [lm_anchored_iff](ReturnLocalCarryOrigin.lean#L170)

Theorem

```lean
theorem lm_anchored_iff :
    lm_anchored Q e o ∧ lm_support Q e ↔ lm_base Q e o ∧ lm_support Q e
```

## ReturnLocalPlane

### [lm_slide](ReturnLocalPlane.lean#L51)

Theorem

```lean
theorem lm_slide (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f M a, ¬ Origin Q f ∧ Slide Q f M ∧ M a o ∧ M o e ∧ Q a e ∧ sx_reach Q e f
```

### [lm_rows](ReturnLocalPlane.lean#L62)

Theorem

```lean
theorem lm_rows (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v
```

### [lm_plane](ReturnLocalPlane.lean#L69)

Theorem

```lean
theorem lm_plane (t : Thin Q) (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f, Spine Q e f o ∧ Anchor Q e
```

### [lm_start](ReturnLocalPlane.lean#L78)

Theorem

```lean
theorem lm_start (t : Thin Q) (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f, Start Q e f o
```

### [lm_start_back](ReturnLocalPlane.lean#L84)

Theorem

```lean
theorem lm_start_back (st : Start Q e f o) :
    Thin Q ∧ lm_base Q e o ∧ lm_support Q e ∧ lm_bound Q e
```

### [lm_thin](ReturnLocalPlane.lean#L92)

Theorem

```lean
theorem lm_thin : Thin Q ∧ lm_law Q e o ↔ pj_law Q e o
```

## ReturnLocalRows

### [lm_old](ReturnLocalRows.lean#L48)

Theorem

```lean
theorem lm_old :
    pj_law Q e o ↔ Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o
```

### [lm_realize](ReturnLocalRows.lean#L54)

Theorem

```lean
theorem lm_realize (h : lm_law Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ pj_law R E O
```

### [lm_marked](ReturnLocalRows.lean#L66)

Theorem

```lean
theorem lm_marked : lm_law Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [lm_growth](ReturnLocalRows.lean#L79)

Theorem

```lean
theorem lm_growth : lm_law Q e o ↔ ∃ M, gr_return Q e o M
```

### [lm_compact](ReturnLocalRows.lean#L82)

Theorem

```lean
theorem lm_compact : (∃ e o, lm_law Q e o) ↔ uf_datum Q
```

## ReturnLocalTwist

### [lm_adjoint](ReturnLocalTwist.lean#L49)

Theorem

```lean
theorem lm_adjoint (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    (∀ x y, ProbeHit Q D x y → ProbeHit Q D y x) ↔
      ∀ x y u v, D x u → D y v → (Q x v ↔ Q u y)
```

### [lm_undo](ReturnLocalTwist.lean#L63)

Theorem

```lean
theorem lm_undo (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (yv : D y v) (x : X) : ProbeHit Q D x v ↔ Q x y
```

### [lm_iv](ReturnLocalTwist.lean#L71)

Theorem

```lean
theorem lm_iv (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (xy : D x y) (yz : D y z) : SameRow Q z x
```

### [lm_twist_row](ReturnLocalTwist.lean#L78)

Theorem

```lean
theorem lm_twist_row (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    SameRow (ProbeHit Q D) x y ↔ SameRow Q x y
```

### [lm_twist_ray](ReturnLocalTwist.lean#L88)

Theorem

```lean
theorem lm_twist_ray (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    Radial (ProbeHit Q D) x y ↔ Radial Q x y
```

### [lm_twist_pair](ReturnLocalTwist.lean#L100)

Theorem

```lean
theorem lm_twist_pair (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    sc_pair (ProbeHit Q D) D D
```

## ReturnLocalSign

### [lm_push_iv](ReturnLocalSign.lean#L50)

Theorem

```lean
theorem lm_push_iv (d : Bridge Q R T) (m : sc_pair Q M M)
    (iv : ∀ {x y z}, M x y → M y z → SameRow Q z x) :
    ∀ {x y z}, ir_push T M x y → ir_push T M y z → SameRow R z x
```

### [lm_classify](ReturnLocalSign.lean#L60)

Theorem

```lean
theorem lm_classify (h : lm_law Q e o) (m : sc_pair Q M M)
    (iv : ∀ {x y z}, M x y → M y z → SameRow Q z x) :
    (∀ {x y}, M x y → SameRow Q x y) ∨ (∀ {x y}, M x y → po_neg Q o x y)
```

### [lm_sign](ReturnLocalSign.lean#L81)

Theorem

```lean
theorem lm_sign (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : lm_law (ProbeHit Q D) e o) :
    (∀ {x y}, D x y → SameRow Q x y) ∨
      (∀ {x y}, D x y → po_neg (ProbeHit Q D) o x y)
```

## ReturnLocalDatum

### [lm_test](ReturnLocalDatum.lean#L50)

Definition

```lean
def lm_test (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧
  lm_anchored (ProbeHit Q D) e o ∧ lm_support (ProbeHit Q D) e ∧
  lm_bound (ProbeHit Q D) e ∧ lm_mobile (ProbeHit Q D) e
```

### [lm_datum](ReturnLocalDatum.lean#L55)

Definition

```lean
def lm_datum (Q : X → X → Prop) := ∃ e o D, lm_test Q e o D
```

### [lm_read](ReturnLocalDatum.lean#L57)

Theorem

```lean
theorem lm_read :
    lm_test Q e o D ↔ (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ lm_law (ProbeHit Q D) e o
```

### [lm_alternative](ReturnLocalDatum.lean#L61)

Theorem

```lean
theorem lm_alternative (v : lm_test Q e o D) :
    Equivalent Q (ProbeHit Q D) ∨ Equivalent Q (po_other (ProbeHit Q D))
```

### [lm_polar](ReturnLocalDatum.lean#L79)

Theorem

```lean
theorem lm_polar : lm_datum Q ↔ po_datum Q
```

### [lm_exact](ReturnLocalDatum.lean#L93)

Theorem

```lean
theorem lm_exact : lm_datum Q ↔ pj_datum Q
```

### [lm_core](ReturnLocalDatum.lean#L96)

Theorem

```lean
theorem lm_core (v : lm_test Q e o D) : Equivalent (po_core Q) (ProbeHit Q D)
```

### [lm_unique](ReturnLocalDatum.lean#L104)

Theorem

```lean
theorem lm_unique (p : lm_test Q e o D) (q : lm_test Q a b M)
    (xu : D x u) (xv : M x v) : SameRow Q u v
```

## ReturnLocalRead

### [lm_fixed_read](ReturnLocalRead.lean#L47)

Theorem

```lean
theorem lm_fixed_read (v : lm_test Q e o D) :
    ∃ M, gr_return (po_core Q) e o M
```

### [lm_fixed_back](ReturnLocalRead.lean#L52)

Theorem

```lean
theorem lm_fixed_back (u : lm_test Q a b D) (g : gr_return (po_core Q) e o M) :
    lm_test Q e o D
```

### [lm_respond](ReturnLocalRead.lean#L56)

Theorem

```lean
theorem lm_respond (v : lm_test Q e o D) :
    rf_solution Q e (Dual Q e true) (Dual Q e false)
```

### [lm_readback](ReturnLocalRead.lean#L62)

Theorem

```lean
theorem lm_readback (h : rf_solution Q e K L) :
    ∃ o D, lm_test Q e o D
```

### [lm_selection](ReturnLocalRead.lean#L70)

Theorem

```lean
theorem lm_selection :
    rf_solution Q e K L ↔ (∃ o D, lm_test Q e o D) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [lm_output](ReturnLocalRead.lean#L79)

Theorem

```lean
theorem lm_output (v : lm_test Q e o D) (h : rf_solution Q a K L) :
    Equivalent (ProbeHit Q D) (Links K) ∧
    (∀ x, Origin Q x ↔ x=o) ∧
    (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

### [lm_same_marks](ReturnLocalRead.lean#L96)

Theorem

```lean
theorem lm_same_marks (u : lm_test Q e o D) (v : lm_test Q a b M) :
    o=b ∧ (∃ N, Bridge Q Q N ∧ N e a) ∧
    ∀ x y z, D x y → M x z → SameRow Q y z
```

## ReturnLocalColumn

### [lm_echo](ReturnLocalColumn.lean#L50)

Definition

```lean
def lm_echo (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x z, K x e z → ∃ y u v, K y e u ∧ K e y v ∧
    ∀ A B, sc_pair Q A B → (ProbeHit Q A z e ↔ ProbeHit Q A u v)
```

### [lm_column](ReturnLocalColumn.lean#L54)

Theorem

```lean
theorem lm_column (p : Spine Q e f o) (ax : pj_axis Q e o)
    (eq : Equivalent Q (Links K)) (r : ReturnsAt K e i o) :
    lm_echo Q e K ↔ cl_full K
```

### [lm_echo_eq](ReturnLocalColumn.lean#L70)

Theorem

```lean
theorem lm_echo_eq (eq : Agree K L) : lm_echo Q e K ↔ lm_echo Q e L
```

### [lm_echo_chart](ReturnLocalColumn.lean#L75)

Theorem

```lean
theorem lm_echo_chart (st : Start Q e f o) :
    lm_mobile Q e ↔ lm_echo Q e (Dual Q e true)
```

### [lm_batch](ReturnLocalColumn.lean#L87)

Theorem

```lean
theorem lm_batch (st : Start Q e f o) :
    lm_echo Q e (ev_kernel Q e) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger (ev_kernel Q e) S T
```

## ReturnLocalFeedback

### [lm_echo_push](ReturnLocalFeedback.lean#L48)

Theorem

```lean
theorem lm_echo_push (g : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (k : ir_carry T K C) (h : lm_echo Q e K) : lm_echo R E C
```

### [lm_prechart](ReturnLocalFeedback.lean#L65)

Theorem

```lean
theorem lm_prechart (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ Start R E F O
```

### [lm_feedback](ReturnLocalFeedback.lean#L77)

Theorem

```lean
theorem lm_feedback (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    lm_mobile Q e ↔ lm_echo Q e (Dual Q e true)
```

### [lm_storage](ReturnLocalFeedback.lean#L88)

Theorem

```lean
theorem lm_storage (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ Start R E F O ∧
      (lm_mobile Q e ↔ ∀ S : Y → Prop, Batch S → (∃ x, S x) →
        ∃ T, cl_larger (ev_kernel R E) S T)
```

### [lm_return_iff](ReturnLocalFeedback.lean#L98)

Theorem

```lean
theorem lm_return_iff :
    lm_test Q e o D ↔ (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧
      lm_anchored (ProbeHit Q D) e o ∧ lm_support (ProbeHit Q D) e ∧
      lm_bound (ProbeHit Q D) e ∧ lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true)
```

## ReturnLocalRecord

### [lm_from_datum](ReturnLocalRecord.lean#L48)

Theorem

```lean
theorem lm_from_datum : lm_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

### [lm_at_unit](ReturnLocalRecord.lean#L53)

Theorem

```lean
theorem lm_at_unit :
    (∃ o D, lm_test Q e o D) ↔ ∃ K, rf_solution Q e K (cs_face_other K) ∧
      (∀ U, cs_object K U ↔ cs_object (cs_face_other K) U) ∧
      (∃ a M, lm_test (Links K) e a M) ∧
      (∃ b N, lm_test (Links (cs_face_other K)) e b N)
```

### [lm_record](ReturnLocalRecord.lean#L67)

Theorem

```lean
theorem lm_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D, lm_test Q e o D ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true)) ∧
      (∃ a M, lm_test (Links K) e a M) ∧ (∃ b N, lm_test (Links L) e b N) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), lm_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D, lm_test R E O D) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnLocalExamples

### [lm_examples](ReturnLocalExamples.lean#L50)

Theorem

```lean
theorem lm_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      lm_datum (Links K) ∧ lm_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b
```

### [lm_missing](ReturnLocalExamples.lean#L61)

Theorem

```lean
theorem lm_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      lm_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o)
```

### [lm_no_echo](ReturnLocalExamples.lean#L70)

Theorem

```lean
theorem lm_no_echo :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      lm_anchored (Links K) e o ∧ lm_support (Links K) e ∧ lm_bound (Links K) e ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ¬ lm_mobile (Links K) e ∧ ¬ lm_echo (Links K) e (Dual (Links K) e true)
```
