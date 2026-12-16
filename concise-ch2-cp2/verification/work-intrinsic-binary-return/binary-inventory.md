# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [binary-audit.json](binary-audit.json).

## BinaryReturnBase

### [br_base](BinaryReturnBase.lean#L36)

Definition

```lean
def br_base (K : X → X → X → Prop) (e f o : X) :=
  (∀ x, Address K e x) ∧ (∀ D, Coupled K D → Transport K D) ∧
    ∃ M, Slide (Links K) f M ∧ M o e
```

## BinaryReturnTable

### [br_axis](BinaryReturnTable.lean#L49)

Definition

```lean
def br_axis (Q : X → X → Prop) (e x : X) :=
  ∃ a, Radial Q e a ∧ SameProbes Q x e a e
```

### [br_change](BinaryReturnTable.lean#L59)

Definition

```lean
def br_change (Q : X → X → Prop) :=
  ∃ D x y z, ProbeSymmetry Q D ∧ D x y ∧ Q x z ∧ ¬ Q y z
```

### [br_entry](BinaryReturnTable.lean#L35)

Definition

```lean
def br_entry (Q : X → X → Prop) (e f o x y b : X) :=
  ∃ a M, Radial Q e a ∧ rl_seen Q x y a e ∧ Slide Q f M ∧ M o e ∧ M a b
```

### [br_projection](BinaryReturnTable.lean#L38)

Definition

```lean
def br_projection (Q : X → X → Prop) (e f o x y u v : X) :=
  ∃ a b c, ShiftEntry Q e f o x y a ∧ ShiftEntry Q e f o y y b ∧
    Radial Q e u ∧ Radial Q e v ∧ PointScale Q e o a u c ∧ PointScale Q e o b v c
```

### [br_stop](BinaryReturnTable.lean#L45)

Definition

```lean
def br_stop (Q : X → X → Prop) (e f o t : X) :=
  ∃ u F x, Inspect Q (ProbeSymmetry Q) (br_trip Q e f o) e o t F x u ∧
    Finished Q F ∧ SameRow Q u e
```

### [br_table](BinaryReturnTable.lean#L54)

Definition

```lean
def br_table (Q : X → X → Prop) (e f o x y z : X) :=
  br_axis Q e x ∧ br_axis Q e y ∧
    ∃ h t b, br_entry Q e f o e e h ∧ br_stop Q e f o t ∧
      br_entry Q e f o x y b ∧ PencilTrack Q e f o b h z t
```

### [br_trip](BinaryReturnTable.lean#L42)

Definition

```lean
def br_trip (Q : X → X → Prop) (e f o x y u z : X) :=
  ∃ v, br_projection Q e f o x y u v ∧ br_projection Q e f o y x v z
```

## BinaryReturnProbe

### [br_address](BinaryReturnProbe.lean#L60)

Theorem

```lean
theorem br_address (s : br_axis L e x) : Address K e x
```

### [br_axes](BinaryReturnProbe.lean#L65)

Theorem

```lean
theorem br_axes (g : Agree K (br_table L e f o)) (seen : ob_occurs K x) : br_axis L e x
```

### [br_basis](BinaryReturnProbe.lean#L92)

Theorem

```lean
theorem br_basis (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x) :
    br_base K e f o
```

### [br_dilate](BinaryReturnProbe.lean#L36)

Theorem

```lean
theorem br_dilate (m : rl_pair L M N) :
    Dilation L (fun x y => Radial L x y ∧ SaturateRows L M x y)
```

### [br_hits](BinaryReturnProbe.lean#L47)

Theorem

```lean
theorem br_hits (m : rl_pair L M N) :
    ProbeHit L M x y ↔
      ProbeHit L (fun a b => Radial L a b ∧ SaturateRows L M a b) x y
```

### [br_lift](BinaryReturnProbe.lean#L87)

Theorem

```lean
theorem br_lift (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (m : rl_pair L M N) : LinkedPair K M N
```

### [br_seen](BinaryReturnProbe.lean#L57)

Theorem

```lean
theorem br_seen (h : SameProbes L x y u v) : rl_seen L x y u v
```

### [br_transfer](BinaryReturnProbe.lean#L73)

Theorem

```lean
theorem br_transfer (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (s : rl_seen L x y u v) : ∀ z, K x y z ↔ K u v z
```

## BinaryReturnOrigin

### [br_axis_hit](BinaryReturnOrigin.lean#L36)

Theorem

```lean
theorem br_axis_hit (g : Agree K (br_table L e f o)) (xy : L x y) : ∃ t, L e t
```

### [br_origin](BinaryReturnOrigin.lean#L58)

Theorem

```lean
theorem br_origin (stop : br_stop Q e f o t) (move : br_change Q) :
    ∃ z, Origin Q z
```

### [br_setup](BinaryReturnOrigin.lean#L67)

Theorem

```lean
theorem br_setup (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) :
    Origin L o ∧ Thin L ∧ AxisOrbit K e o ∧ ∃ t, L e t
```

### [br_thin](BinaryReturnOrigin.lean#L49)

Theorem

```lean
theorem br_thin (stop : br_stop L e f o t) : Thin L
```

### [br_unit](BinaryReturnOrigin.lean#L84)

Theorem

```lean
theorem br_unit (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) : ConstantRow K o e
```

## BinaryReturnNearRaw

### [bn_cross](BinaryReturnNearRaw.lean#L37)

Theorem

```lean
theorem bn_cross (ho : Origin L o) (g : br_base K e f o)
    (ay : Aligned L f y) (px : Partner K e x) : ¬ Links K y x
```

### [bn_decide](BinaryReturnNearRaw.lean#L78)

Theorem

```lean
theorem bn_decide (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (et : Links K e t) (pt : Partner K e t)
    (au : Aligned L e u) (read : on_read K x f u v) :
    (∃ z, Partner K f z ∧ Links K x z) ∨
    (∀ M N, LinkedPair K M N → ¬ ProbeHit L M x f)
```

### [bn_live](BinaryReturnNearRaw.lean#L46)

Theorem

```lean
theorem bn_live (ho : Origin L o) (g : br_base K e f o)
    (et : Links K e t) : ¬ Origin L f
```

### [bn_pivot_tilt](BinaryReturnNearRaw.lean#L101)

Theorem

```lean
theorem bn_pivot_tilt (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : rn_tilt K e f
```

### [bn_probe](BinaryReturnNearRaw.lean#L70)

Theorem

```lean
theorem bn_probe (g : br_base K e f o)
    (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t
```

### [bn_row](BinaryReturnNearRaw.lean#L59)

Theorem

```lean
theorem bn_row (g : br_base K e f o) (row : SameRow L x y) :
    Partner K x y
```

### [bn_zero](BinaryReturnNearRaw.lean#L51)

Theorem

```lean
theorem bn_zero (ho : Origin L o) (cov : AxisCover K e o)
    (g : br_base K e f o) (a : Aligned L f x) : Same L e o x
```

## BinaryReturnNearView

### [bn_vertical](BinaryReturnNearView.lean#L63)

Theorem

```lean
theorem bn_vertical (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (view : on_sight K e f) :
    on_vertical K e f o
```

### [bn_vpin](BinaryReturnNearView.lean#L79)

Theorem

```lean
theorem bn_vpin (det : rl_detect L e f) (g : br_base K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (vt : on_vertical K e f o) :
    on_pin K e f
```

### [bn_watch](BinaryReturnNearView.lean#L36)

Theorem

```lean
theorem bn_watch (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_sight K e f
```

## BinaryReturnNearLift

### [bn_lift](BinaryReturnNearLift.lean#L48)

Theorem

```lean
theorem bn_lift (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o)
    (q : rn_matrix K e f a b) : on_single K e f a b
```

### [bn_near](BinaryReturnNearLift.lean#L86)

Theorem

```lean
theorem bn_near (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) (vt : on_vertical K e f o) : lg_near K e
```

### [bn_reduce](BinaryReturnNearLift.lean#L36)

Theorem

```lean
theorem bn_reduce (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t) (x : X) :
    x=o ∨ ∃ M N y, LinkedPair K M N ∧ M y x ∧ (Links K e y ∨ y=f)
```

### [bn_spread](BinaryReturnNearLift.lean#L64)

Theorem

```lean
theorem bn_spread (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t)
    (q : on_single K e f a b) : on_pair K e f a b
```

## BinaryReturnNearOrient

### [bn_orient](BinaryReturnNearOrient.lean#L54)

Theorem

```lean
theorem bn_orient (g : br_base K e f o) (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) (ex : Links K e x) : RawOrient K e
```

### [bn_second](BinaryReturnNearOrient.lean#L36)

Theorem

```lean
theorem bn_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : br_base K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f
```

## BinaryReturnMoveProbe

### [bn_move_change](BinaryReturnMoveProbe.lean#L41)

Theorem

```lean
theorem bn_move_change (s : Equivalent Q R) : br_change Q ↔ br_change R
```

### [bn_move_once](BinaryReturnMoveProbe.lean#L66)

Theorem

```lean
theorem bn_move_once (s : Equivalent Q R) (e o : X) : rl_once Q e o ↔ rl_once R e o
```

### [bn_move_pair](BinaryReturnMoveProbe.lean#L46)

Theorem

```lean
theorem bn_move_pair (s : Equivalent Q R) (m : rl_pair Q M N) : rl_pair R M N
```

### [bn_move_patch](BinaryReturnMoveProbe.lean#L91)

Theorem

```lean
theorem bn_move_patch (s : Equivalent Q R) (e f : X) :
    rl_patch Q e f ↔ rl_patch R e f
```

### [bn_move_round](BinaryReturnMoveProbe.lean#L57)

Theorem

```lean
theorem bn_move_round (s : Equivalent Q R) (e o : X) : rl_round Q e o ↔ rl_round R e o
```

### [bn_move_rule](BinaryReturnMoveProbe.lean#L95)

Theorem

```lean
theorem bn_move_rule (s : Equivalent Q R) (e f o : X) :
    rl_rule Q e f o ↔ rl_rule R e f o
```

### [bn_move_seen](BinaryReturnMoveProbe.lean#L50)

Theorem

```lean
theorem bn_move_seen (s : Equivalent Q R) (h : rl_seen Q x y u v) :
    rl_seen R x y u v
```

### [bn_move_symmetry](BinaryReturnMoveProbe.lean#L37)

Theorem

```lean
theorem bn_move_symmetry (s : Equivalent Q R) (m : ProbeSymmetry Q D) :
    ProbeSymmetry R D
```

### [bn_patch_to](BinaryReturnMoveProbe.lean#L74)

Theorem

```lean
theorem bn_patch_to (s : Equivalent Q R) (test : rl_patch Q e f) : rl_patch R e f
```

## BinaryReturnMoveScan

### [bn_move_axis](BinaryReturnMoveScan.lean#L38)

Theorem

```lean
theorem bn_move_axis (s : Equivalent Q R) (e x : X) : br_axis Q e x ↔ br_axis R e x
```

### [bn_move_entry](BinaryReturnMoveScan.lean#L41)

Theorem

```lean
theorem bn_move_entry (s : Equivalent Q R) (e f o x y a : X) :
    br_entry Q e f o x y a ↔ br_entry R e f o x y a
```

### [bn_move_projection](BinaryReturnMoveScan.lean#L58)

Theorem

```lean
theorem bn_move_projection (s : Equivalent Q R) (e f o x y u v : X) :
    br_projection Q e f o x y u v ↔ br_projection R e f o x y u v
```

### [bn_move_scale](BinaryReturnMoveScan.lean#L53)

Theorem

```lean
theorem bn_move_scale (s : Equivalent Q R) (e o a x y : X) :
    PointScale Q e o a x y ↔ PointScale R e o a x y
```

### [bn_move_shift](BinaryReturnMoveScan.lean#L47)

Theorem

```lean
theorem bn_move_shift (s : Equivalent Q R) (e f o x y a : X) :
    ShiftEntry Q e f o x y a ↔ ShiftEntry R e f o x y a
```

### [bn_move_slide](BinaryReturnMoveScan.lean#L35)

Theorem

```lean
theorem bn_move_slide (s : Equivalent Q R) (m : Slide Q f M) :
    Slide R f M := ⟨parallel_under s m.toParallel,fun t => (s.same _ _ _).mp (m.along t)⟩

theorem bn_move_axis (s : Equivalent Q R) (e x : X) : br_axis Q e x ↔ br_axis R e x
```

### [bn_move_stop](BinaryReturnMoveScan.lean#L94)

Theorem

```lean
theorem bn_move_stop (s : Equivalent Q R) (e f o t : X) :
    br_stop Q e f o t ↔ br_stop R e f o t
```

### [bn_move_trip](BinaryReturnMoveScan.lean#L65)

Theorem

```lean
theorem bn_move_trip (s : Equivalent Q R) (e f o x y u v : X) :
    br_trip Q e f o x y u v ↔ br_trip R e f o x y u v
```

### [bn_stop_to](BinaryReturnMoveScan.lean#L73)

Theorem

```lean
theorem bn_stop_to (s : Equivalent Q R) (h : br_stop Q e f o t) :
    br_stop R e f o t
```

## BinaryReturnMove

### [bn_move_along](BinaryReturnMove.lean#L35)

Theorem

```lean
theorem bn_move_along (s : Equivalent Q R) (m : AlongPencil Q k M) :
    AlongPencil R k M
```

### [bn_move_column](BinaryReturnMove.lean#L41)

Theorem

```lean
theorem bn_move_column (s : Equivalent Q R) (h : PencilColumn Q o x y u) :
    PencilColumn R o x y u
```

### [bn_move_grid](BinaryReturnMove.lean#L55)

Theorem

```lean
theorem bn_move_grid (s : Equivalent Q R) (h : Grid Q e f a b z) :
    Grid R e f a b z
```

### [bn_move_panel](BinaryReturnMove.lean#L62)

Theorem

```lean
theorem bn_move_panel (s : Equivalent Q R) (h : PencilPanel Q e f o a b c d) :
    PencilPanel R e f o a b c d
```

### [bn_move_path](BinaryReturnMove.lean#L49)

Theorem

```lean
theorem bn_move_path (s : Equivalent Q R) (h : PencilPath Q o x y u v) :
    PencilPath R o x y u v
```

### [bn_move_table](BinaryReturnMove.lean#L75)

Theorem

```lean
theorem bn_move_table (s : Equivalent Q R) (e f o : X) :
    Agree (br_table Q e f o) (br_table R e f o)
```

### [bn_move_track](BinaryReturnMove.lean#L68)

Theorem

```lean
theorem bn_move_track (s : Equivalent Q R) (p : PencilTrack Q e f o b h z t) :
    PencilTrack R e f o b h z t
```

## BinaryReturnRows

### [br_global](BinaryReturnRows.lean#L71)

Theorem

```lean
theorem br_global (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (test : rl_patch L e f) : rl_detect L e f
```

### [br_local_row](BinaryReturnRows.lean#L55)

Theorem

```lean
theorem br_local_row (test : rl_patch L e f) (ex : L e x) (ey : L e y)
    (sx : Same L e x y) (sy : Same L f x y) : SameRow L x y
```

### [br_pivot](BinaryReturnRows.lean#L37)

Theorem

```lean
theorem br_pivot (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o) (test : rl_patch L e f) : rn_pivot K e f
```

## BinaryReturnFrame

### [br_exchange](BinaryReturnFrame.lean#L45)

Theorem

```lean
theorem br_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D
```

### [br_frame](BinaryReturnFrame.lean#L126)

Theorem

```lean
theorem br_frame (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ WeakSite L e i o ∧ Spine L e i o
```

### [br_frame_at](BinaryReturnFrame.lean#L106)

Theorem

```lean
theorem br_frame_at (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ WeakSite L e i o ∧ Spine L e i o
```

### [br_orient](BinaryReturnFrame.lean#L36)

Theorem

```lean
theorem br_orient (g : br_base K e f o)
    (sweep : RawOrient K e) : Orient K e
```

## BinaryReturnExpand

### [br_all_axes](BinaryReturnExpand.lean#L64)

Theorem

```lean
theorem br_all_axes (p : Spine Q e f o) (x : X) : br_axis Q e x
```

### [br_all_probes](BinaryReturnExpand.lean#L52)

Theorem

```lean
theorem br_all_probes (p : Spine L e f o) (one : rl_once L e o) :
    rl_seen L x y u v ↔ SameProbes L x y u v
```

### [br_change_of](BinaryReturnExpand.lean#L83)

Theorem

```lean
theorem br_change_of (r : ReturnsAt K e f o) : br_change L
```

### [br_expand](BinaryReturnExpand.lean#L73)

Theorem

```lean
theorem br_expand (p : Spine L e f o) (one : rl_once L e o) (x y z : X) :
    br_table L e f o x y z ↔ Evolve L e f o (br_stop L e f o) x y z
```

### [br_pick](BinaryReturnExpand.lean#L38)

Theorem

```lean
theorem br_pick (p : Spine L e f o) (one : rl_once L e o)
    (dil : Dilation L D) (old : ProbeHit L D x y) :
    ∃ M N, rl_pair L M N ∧ ∀ a b, ProbeHit L M a b ↔ ProbeHit L D a b
```

### [br_shift](BinaryReturnExpand.lean#L68)

Theorem

```lean
theorem br_shift (p : Spine L e f o) (one : rl_once L e o) (x y t : X) :
    br_entry L e f o x y t ↔ ShiftEntry L e f o x y t
```

## BinaryReturnStop

### [br_answers](BinaryReturnStop.lean#L62)

Theorem

```lean
theorem br_answers {B : X → Prop} (a : Expansion L K e f o B)
    (one : rl_once L e o) (x y z : X) :
    br_table L e f o x y z ↔ Observe L K e f o x y z
```

### [br_clock](BinaryReturnStop.lean#L42)

Theorem

```lean
theorem br_clock (p : Spine Q e f o) (anc : Anchor Q e) (t : X) :
    br_stop Q e f o t ↔ ReturnTo Q (ProbeSymmetry Q) e f o t
```

### [br_closed](BinaryReturnStop.lean#L73)

Theorem

```lean
theorem br_closed (w : Trial K e f o) (site : WeakSite L e f o) (p : Spine L e f o)
    (one : rl_once L e o) (g : Agree K (br_table L e f o)) : ReturnsAt K e f o
```

### [br_label_stop](BinaryReturnStop.lean#L58)

Theorem

```lean
theorem br_label_stop {B : X → Prop} (a : Expansion Q K e f o B) (t : X) :
    br_stop Q e f o t ↔ TableReturnTo Q K e f o t
```

### [br_project](BinaryReturnStop.lean#L36)

Theorem

```lean
theorem br_project (p : Spine Q e f o) (anc : Anchor Q e) (x y u v : X) :
    br_projection Q e f o x y u v ↔ RowProjection Q e f o x y u v
```

### [br_read_of](BinaryReturnStop.lean#L69)

Theorem

```lean
theorem br_read_of (r : ReturnsAt K e f o) :
    Agree K (br_table L e f o)
```

## BinaryReturnReframe

### [br_ordinary](BinaryReturnReframe.lean#L88)

Theorem

```lean
theorem br_ordinary (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [br_path](BinaryReturnReframe.lean#L56)

Theorem

```lean
theorem br_path (p : Spine L e i o) (w : Trial K e i o) (f b h z t : X) :
    JointTrack K e f o b h z t ↔ PencilTrack L e f o b h z t
```

### [br_pulse](BinaryReturnReframe.lean#L40)

Theorem

```lean
theorem br_pulse (pi : Partner K f i) (t : X) :
    br_stop L e f o t ↔ br_stop L e i o t
```

### [br_reframe](BinaryReturnReframe.lean#L66)

Theorem

```lean
theorem br_reframe (p : Spine L e i o) (w : Trial K e i o) (pi : Partner K f i) :
    Agree (br_table L e f o) (br_table L e i o)
```

### [br_slide](BinaryReturnReframe.lean#L36)

Theorem

```lean
theorem br_slide (pi : Partner K f i) : Slide L f M ↔ Slide L i M
```

## BinaryReturnWeak

### [br_begin](BinaryReturnWeak.lean#L42)

Theorem

```lean
theorem br_begin (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    br_weak K e f o
```

### [br_not_empty](BinaryReturnWeak.lean#L83)

Theorem

```lean
theorem br_not_empty (q : br_weak K e f o) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [br_pin](BinaryReturnWeak.lean#L90)

Theorem

```lean
theorem br_pin (q : br_weak K e f o)
    (pin : ∀ i, Partner K f i → ReturnsAt K e i o → SameRow L x y) : SameRow L x y
```

### [br_weak](BinaryReturnWeak.lean#L38)

Definition

```lean
def br_weak (K : X → X → X → Prop) (e f o : X) :=
  br_base K e f o ∧ AxisCover K e o ∧ Origin (Links K) o ∧ (¬ Origin (Links K) e) ∧
    ∀ x y, Links K x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [br_zero](BinaryReturnWeak.lean#L87)

Theorem

```lean
theorem br_zero (q : br_weak K e f o) (z : Origin L x) : x=o
```

## BinaryReturnClock

### [br_first](BinaryReturnClock.lean#L70)

Theorem

```lean
theorem br_first (path : PencilTrack L e f o a h z t) (ne : t≠e) :
    ∃ b, PencilPanel L e f o e h b e
```

### [br_height_ne](BinaryReturnClock.lean#L78)

Theorem

```lean
theorem br_height_ne (q : br_weak K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v) (different : h≠e) : v≠y
```

### [br_start](BinaryReturnClock.lean#L36)

Theorem

```lean
theorem br_start (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h)
    (stop : br_stop L e f o t) (path : PencilTrack L e f o a h z t) :
    t≠e ∧ h≠e ∧ h≠o
```

## BinaryReturnColumn

### [br_along](BinaryReturnColumn.lean#L38)

Theorem

```lean
theorem br_along (q : br_weak K e f o) (sy : Same L e o y)
    (c : PencilColumn L o x y z) : Same L e x z
```

### [br_displace](BinaryReturnColumn.lean#L50)

Theorem

```lean
theorem br_displace (q : br_weak K e f o) (gx : Grid L e f e o x)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (path : PencilPath L o x y u v) (different : h≠e) :
    ∃ k D, ¬ Origin L k ∧ AlongPencil L k D ∧ D o y
```

### [br_rescale](BinaryReturnColumn.lean#L79)

Theorem

```lean
theorem br_rescale (q : br_weak K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (m : LinkedPair K M N) (eh : M e h) (vu : M v u) : SameRow L u y
```

## BinaryReturnCancel

### [br_clear](BinaryReturnCancel.lean#L55)

Theorem

```lean
theorem br_clear (q : br_weak K e f o)
    (nk : ¬ Origin L k) (a : AlongPencil L k D) (ov : D o v) :
    PencilColumn L o v v o
```

### [br_minus](BinaryReturnCancel.lean#L38)

Theorem

```lean
theorem br_minus (q : br_weak K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o) :
    Partner K e x
```

## BinaryReturnZero

### [br_pull](BinaryReturnZero.lean#L39)

Theorem

```lean
theorem br_pull (q : br_weak K e f o)
    (m : LinkedPair K M N) (vu : M v u) (row : SameRow L u y)
    (nk : ¬ Origin L k) (d : AlongPencil L k D) (oy : D o y) :
    PencilColumn L o v v o
```

### [br_track](BinaryReturnZero.lean#L85)

Theorem

```lean
theorem br_track (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h) (stop : br_stop L e f o t)
    (path : PencilTrack L e f o a h z t) : PencilTrack L e f o o h o t
```

### [br_vertical](BinaryReturnZero.lean#L63)

Theorem

```lean
theorem br_vertical (q : br_weak K e f o) (g : Agree K (br_table L e f o))
    (miss : ¬ K e e e) (tick : br_entry L e f o e e h) (stop : br_stop L e f o t)
    (path : PencilTrack L e f o a h z t) :
    ∃ v, Grid L e f o e v ∧ PencilColumn L o v v o
```

### [br_zero_path](BinaryReturnZero.lean#L75)

Theorem

```lean
theorem br_zero_path (q : br_weak K e f o) (cv : PencilColumn L o v v o) (a : X) :
    PencilPath L o a o o v
```

## BinaryReturnHit

### [br_double](BinaryReturnHit.lean#L78)

Theorem

```lean
theorem br_double (m : rl_pair Q M N) : rl_pair Q (Chain M M) (Chain N N)
```

### [br_hit](BinaryReturnHit.lean#L39)

Theorem

```lean
theorem br_hit (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (q : br_weak K e f o) :
    ∃ x, Partner K e x ∧ K x e o ∧ L x e
```

### [br_motion](BinaryReturnHit.lean#L68)

Theorem

```lean
theorem br_motion (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (one : rl_once L e o) (test : rl_patch L e f) : ¬ K e e e ↔ br_change L
```

### [br_once](BinaryReturnHit.lean#L94)

Theorem

```lean
theorem br_once (rep : rl_round L e o) : rl_once L e o
```

### [br_return](BinaryReturnHit.lean#L61)

Theorem

```lean
theorem br_return (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

## BinaryReturnLaw

### [br_fixed](BinaryReturnLaw.lean#L84)

Theorem

```lean
theorem br_fixed :
    (∃ f, br_law Q e f o ∧ rl_round Q e o) ↔
      ∃ (A : X → X → X → Prop) (i : X), Equivalent Q (Links A) ∧ pp_input A e i o
```

### [br_law](BinaryReturnLaw.lean#L39)

Definition

```lean
def br_law (Q : X → X → Prop) (e f o : X) :=
  let A := br_table Q e f o
  Equivalent Q (Links A) ∧ (∀ x, (∃ y, A x x y) ∧ ¬ A x x x) ∧ rl_patch Q e f
```

### [br_law_of](BinaryReturnLaw.lean#L47)

Theorem

```lean
theorem br_law_of (r : ReturnsAt K e f o) (s : Equivalent Q L) : br_law Q e f o
```

### [br_once_of](BinaryReturnLaw.lean#L68)

Theorem

```lean
theorem br_once_of (h : br_law Q e f o) (rep : rl_round Q e o) : rl_once Q e o
```

### [br_part](BinaryReturnLaw.lean#L43)

Theorem

```lean
theorem br_part (h : br_law Q e f o) (x : X) : ob_occurs (br_table Q e f o) x
```

### [br_plain](BinaryReturnLaw.lean#L95)

Theorem

```lean
theorem br_plain :
    (∃ f, br_law Q e f o ∧ rl_once Q e o) ↔ ∃ i, Start Q e i o
```

### [br_select](BinaryReturnLaw.lean#L71)

Theorem

```lean
theorem br_select (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ i, Partner A f i ∧ pp_input A e i o
```

### [br_single](BinaryReturnLaw.lean#L62)

Theorem

```lean
theorem br_single (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i, Partner A f i ∧ ReturnsAt A e i o
```

### [br_solution](BinaryReturnLaw.lean#L77)

Theorem

```lean
theorem br_solution (h : br_law Q e f o) (rep : rl_round Q e o) :
    cl_datum (br_table Q e f o)
```

## BinaryReturnUnit

### [br_measure](BinaryReturnUnit.lean#L39)

Theorem

```lean
theorem br_measure (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    Agree A (Dual Q e true) ∧ Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true)
```

### [br_paired](BinaryReturnUnit.lean#L63)

Theorem

```lean
theorem br_paired (h : br_law Q e f o) (one : rl_once Q e o) (M N : X → X → Prop) :
    LinkedPair (br_table Q e f o) M N ↔ rl_pair Q M N
```

### [br_realizes](BinaryReturnUnit.lean#L34)

Theorem

```lean
theorem br_realizes (h : br_law Q e f o) (one : rl_once Q e o) :
    ∃ i, RealizesTable Q e i o (br_table Q e f o)
```

### [br_repeat_iff](BinaryReturnUnit.lean#L71)

Theorem

```lean
theorem br_repeat_iff (h : br_law Q e f o) (one : rl_once Q e o) :
    rl_round Q e o ↔ contact_repeat Q
```

### [br_symmetry](BinaryReturnUnit.lean#L53)

Theorem

```lean
theorem br_symmetry (h : br_law Q e f o) (one : rl_once Q e o) (D : X → X → Prop) :
    Transport (br_table Q e f o) D ↔ ProbeSymmetry Q D
```

### [br_unit_iff](BinaryReturnUnit.lean#L46)

Theorem

```lean
theorem br_unit_iff (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (other : rl_once Q a c) :
    c=o ∧ (Agree (br_table Q e f o) (br_table Q a b c) ↔ e=a)
```

### [br_unit_orbit](BinaryReturnUnit.lean#L76)

Theorem

```lean
theorem br_unit_orbit (h : br_law Q e f o) (rep : rl_round Q e o) (a c : X) :
    (∃ b, br_law Q a b c ∧ rl_round Q a c) ↔
      c=o ∧ DistinctAxis Q a ∧ ∃ D, Transport (br_table Q e f o) D ∧ D e a
```

## BinaryReturnOpposite

### [br_coherent](BinaryReturnOpposite.lean#L37)

Theorem

```lean
theorem br_coherent (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (two : rl_once Q a c) (D : X → X → Prop) :
    let A := br_table Q e f o
    let B := br_table Q a b c
    Transport A D ∧ D e a ↔ CoherentMove D Q Q e a A B ∧
      (∀ x y u v, D u v → (A x y u ↔ B x y v))
```

### [br_opposite](BinaryReturnOpposite.lean#L73)

Theorem

```lean
theorem br_opposite (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ a b, let B := br_table Q a b o
      Radial Q e a ∧ IntrinsicSum Q a e o ∧ Q a e ∧ a≠e ∧
      br_law Q a b o ∧ rl_round Q a o ∧
      (∀ x, A o x e ∧ B o x a ∧ ¬ B o x e) ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      (∀ M N, LinkedPair A M N ↔ LinkedPair B M N) ∧
      ∃ D, Transport A D ∧ D e a ∧ CoherentMove D Q Q e a A B
```

### [br_same_actions](BinaryReturnOpposite.lean#L62)

Theorem

```lean
theorem br_same_actions (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (two : rl_once Q a c) :
    let A := br_table Q e f o
    let B := br_table Q a b c
    (∀ D, Transport A D ↔ Transport B D) ∧
    (∀ M N, LinkedPair A M N ↔ LinkedPair B M N)
```

## BinaryReturnNat

### [bn_nat_degree](BinaryReturnNat.lean#L72)

Theorem

```lean
theorem bn_nat_degree (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i t d, Partner A f i ∧ ReturnsAt A e i o ∧ Plus (Links A) e i e e t ∧ A e e d ∧
      ∀ n : Nat, Power (Links A) e i t n d ↔ n=3
```

### [bn_unique_degree](BinaryReturnNat.lean#L36)

Theorem

```lean
theorem bn_unique_degree (r : ReturnsAt K e f o) (row : K x x d)
    (nx : ¬ Origin (Links K) x) (rt : Radial (Links K) e t)
    {n m : Nat} (hn : Power (Links K) e f t n d)
    (hm : Power (Links K) e f t m d) : n=m
```

### [bn_unit_degree](BinaryReturnNat.lean#L54)

Theorem

```lean
theorem bn_unit_degree (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e t) (cell : K e e d) (n : Nat) :
    Power (Links K) e f t n d ↔ n=3
```

## BinaryReturnDegree

### [br_degree](BinaryReturnDegree.lean#L80)

Theorem

```lean
theorem br_degree (h : br_law Q e f o) (one : rl_once Q e o)
    (st : Start Q e i o) (two : Projective.plus Q e e e t) (m : SuccessorPoint Q e j) :
    Agree (AtIndex Q e i o j) (br_table Q e f o) ↔ Projective.plus Q e t e j
```

### [br_survey](BinaryReturnDegree.lean#L53)

Theorem

```lean
theorem br_survey (h : br_law Q e f o) (one : rl_once Q e o)
    (g : SurveyInput Q K e i o) :
    let A := br_table Q e f o
    (OrbitReturn Q K e i o ↔ Agree K A) ∧
    (Agree K A ↔ ∃ d, A e e d ∧ K e e d)
```

### [br_width](BinaryReturnDegree.lean#L36)

Theorem

```lean
theorem br_width (h : br_law Q e f o) (one : rl_once Q e o)
    (cell : br_table Q e f o e e d) (two : Projective.plus Q e e e t) (j : X) :
    Projective.exponent Q e t j d ↔ Projective.plus Q e t e j
```

## BinaryReturnDatum

### [br_all](BinaryReturnDatum.lean#L62)

Theorem

```lean
theorem br_all (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ cl_datum K
```

### [br_contact](BinaryReturnDatum.lean#L49)

Theorem

```lean
theorem br_contact :
    br_datum Q ↔ (∃ e i o, Start Q e i o) ∧ contact_repeat Q
```

### [br_datum](BinaryReturnDatum.lean#L36)

Definition

```lean
def br_datum (Q : X → X → Prop) :=
  ∃ e f o, br_law Q e f o ∧ rl_round Q e o
```

### [br_iff](BinaryReturnDatum.lean#L39)

Theorem

```lean
theorem br_iff :
    br_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A
```

### [br_scale](BinaryReturnDatum.lean#L72)

Theorem

```lean
theorem br_scale (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i, ReturnsAt A e i o ∧
      (∀ a b c, ReturnsAt A a b c → c=o ∧ a=e) ∧
      (∀ c, (∀ x y z, A x y z → ∃ w, Times (Links A) e i c z w ∧ A x y w) ↔ c=e) ∧
      ∀ K : X → X → X → Prop, Equivalent Q (Links K) →
        ∀ a b c, ReturnsAt K a b c → c=o ∧ (Agree K A ↔ K o o e)
```

## BinaryReturnOperators

### [br_joint](BinaryReturnOperators.lean#L44)

Theorem

```lean
theorem br_joint (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔
    (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response K e i x (n+n+1) (m+m) w) ∧
    ∃ v, SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    (¬ ordered_eq2 (E,Z p) (Z p,Z p)) ∧
    ∃ I : Rc, ordered_phase p I ∧
      (∃ w s t, SameProbes (Links K) e e w e ∧ K w v s ∧ K v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : V, ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := (E,Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z)))
```

### [br_operators](BinaryReturnOperators.lean#L87)

Theorem

```lean
theorem br_operators (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ j, Partner A f j ∧ ∃ r : ReturnsAt A e j o,
    (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response A e j x (n+n+1) (m+m) w) ∧
    ∃ v, SameProbes (Links A) e e v e ∧ ¬ SameRow (Links A) v e ∧
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    (¬ ordered_eq2 ((polar_code_one (Links A) e),Z p) (Z p,Z p)) ∧
    ∃ I : (polar_code_carrier (Links A) e), ordered_phase p I ∧
      (∃ w s t, SameProbes (Links A) e e w e ∧ A w v s ∧ A v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : (polar_code_carrier (Links A) e × polar_code_carrier (Links A) e), ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := ((polar_code_one (Links A) e),Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p (polar_code_one (Links A) e)) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z)))
```

## BinaryReturnExamples

### [br_failure](BinaryReturnExamples.lean#L36)

Theorem

```lean
theorem br_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K)
```

### [br_real](BinaryReturnExamples.lean#L42)

Theorem

```lean
theorem br_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v)
```

### [br_skew](BinaryReturnExamples.lean#L55)

Theorem

```lean
theorem br_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v)
```

## BinaryReturnClass

### [br_class](BinaryReturnClass.lean#L49)

Theorem

```lean
theorem br_class {B : X → X → X → Prop}
    (s : Equivalent Q (Links K)) (d : cl_datum K)
    (t : Equivalent Q (Links B)) (g : cl_datum B) :
    ∃ e a o, Origin Q o ∧ K o o e ∧ B o o a ∧ (Agree K B ↔ e=a) ∧
      (∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a K B) ∧
      ∀ D, ProbeSymmetry Q D → (Corresponds D K B ↔ D e a)
```

### [br_fibre](BinaryReturnClass.lean#L37)

Theorem

```lean
theorem br_fibre (s : Equivalent Q (Links K)) (d : cl_datum K) :
    ∃ e f o, br_law Q e f o ∧ rl_round Q e o ∧
      Agree K (br_table Q e f o) ∧ RealizesTable Q e f o K
```

### [br_not_fixed](BinaryReturnClass.lean#L68)

Theorem

```lean
theorem br_not_fixed (s : Equivalent Q (Links K)) (d : cl_datum K) :
    ∃ D, ProbeSymmetry Q D ∧ Transport K D ∧ ¬ Corresponds D K K
```

## BinaryReturnProducts

### [br_ceiling](BinaryReturnProducts.lean#L44)

Theorem

```lean
theorem br_ceiling (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e i x (2^(k+1)+1) (2^(k+1)) w
```

### [br_phase](BinaryReturnProducts.lean#L55)

Theorem

```lean
theorem br_phase (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) (q : br_datum Q) :
    let p := r.spine
    (¬ ∀ x y, Adjoint (Links K) e i x y → x=y) ∧
    ∃ a, ordered_phase p a ∧ ordered_products p (ordered_scale p a) ∧
      ∀ d, ordered_products p d ↔ ∃ b,
        (polar_code_eq b a ∨ polar_code_eq b (polar_code_neg p a)) ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale p b v)
```

### [br_products](BinaryReturnProducts.lean#L35)

Theorem

```lean
theorem br_products (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e i x (n+n+1) (m+m) w
```

### [br_products_without_heat](BinaryReturnProducts.lean#L95)

Theorem

```lean
theorem br_products_without_heat :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧ ¬ br_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w
```

### [br_signs_without_products](BinaryReturnProducts.lean#L69)

Theorem

```lean
theorem br_signs_without_products :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧ ¬ br_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a
```

## BinaryReturnEntry

### [br_exists](BinaryReturnEntry.lean#L61)

Theorem

```lean
theorem br_exists :
    ∃ (X : Type) (Q : X → X → Prop), br_datum Q ∧
    ∃ e f o a b,
      let A := br_table Q e f o
      let B := br_table Q a b o
      Q a e ∧ a≠e ∧ Equivalent Q (Links A) ∧ Equivalent Q (Links B) ∧
      cl_datum A ∧ cl_datum B ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      (∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a A B) ∧
      (∀ n : Nat, fold_record A n (br_datum Q)) ∧
      ∃ i t d, ReturnsAt A e i o ∧ Plus (Links A) e i e e t ∧ A e e d ∧
        ∀ n : Nat, Power (Links A) e i t n d ↔ n=3
```

### [br_record](BinaryReturnEntry.lean#L37)

Theorem

```lean
theorem br_record (n : Nat) :
    br_datum Q ↔ ∃ e f o,
      let A := br_table Q e f o
      let R := fold_record A n
      R (br_law Q e f o) ∧ R (rl_round Q e o) ∧ R (br_datum Q) ∧
      R (br_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ cl_datum K) ∧
      R (cl_datum A) ∧
      R (Agree A (Dual Q e true) ∧ Agree (ReadQ A) (Projective.quadrance Q e true) ∧
        Agree (ReadS A) (Projective.spread Q e true)) ∧
      R (∃ D, ProbeSymmetry Q D ∧ Transport A D ∧ ¬ Corresponds D A A) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P)
```
