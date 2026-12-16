# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [observed-audit.json](observed-audit.json).

## ObservedNearBasis

### [on_equal](ObservedNearBasis.lean#L61)

Theorem

```lean
theorem on_equal (x : X) (r : on_match K e f a b x u)
    (s : on_match K e f a b x v) : on_match K e f e f u v
```

### [on_eval](ObservedNearBasis.lean#L50)

Theorem

```lean
theorem on_eval (r : on_read K x a u e) : Links K x a ↔ Links K u e
```

### [on_follow](ObservedNearBasis.lean#L83)

Theorem

```lean
theorem on_follow (m : LinkedPair K M N) (xy : M x y) (uv : M u v)
    (p : on_match K e f a b x u) : on_match K e f a b y v
```

### [on_match](ObservedNearBasis.lean#L47)

Definition

```lean
def on_match (K : X → X → X → Prop) (e f a b x u : X) :=
  on_read K x a u e ∧ on_read K x b u f
```

### [on_move](ObservedNearBasis.lean#L77)

Theorem

```lean
theorem on_move (m : LinkedPair K M N) (xy : M x y) (uv : M u v)
    (p : on_read K x a u e) : on_read K y a v e
```

### [on_read](ObservedNearBasis.lean#L42)

Definition

```lean
def on_read (K : X → X → X → Prop) (x a u e : X) :=
  ∀ M N, LinkedPair K M N →
    (ProbeHit (Links K) M x a ↔ ProbeHit (Links K) M u e)
```

### [on_same](ObservedNearBasis.lean#L55)

Theorem

```lean
theorem on_same (r : on_read K x e y e) (p : Partner K e a) :
    Links K x a ↔ Links K y a
```

### [on_shift](ObservedNearBasis.lean#L68)

Theorem

```lean
theorem on_shift (m : LinkedPair K M N) (U : X → X → Prop) (xy : M x y) (a : X) :
    ProbeHit L U y a ↔ ProbeHit L (Chain U (Reverse N)) x a
```

## ObservedNearJoin

### [on_center](ObservedNearJoin.lean#L80)

Theorem

```lean
theorem on_center (pin : on_pin K e f) (q : on_pair K e f a b)
    (av : on_match K e f a b a v) : SameRow L e v
```

### [on_coupled](ObservedNearJoin.lean#L68)

Theorem

```lean
theorem on_coupled (pin : on_pin K e f) (q : on_pair K e f a b) :
    Coupled K (on_match K e f a b)
```

### [on_join](ObservedNearJoin.lean#L59)

Theorem

```lean
theorem on_join (pin : on_pin K e f) (q : on_pair K e f a b)
    (xu : on_match K e f a b x u) (yv : on_match K e f a b y v) :
    Links K x y ↔ Links K u v
```

### [on_pair](ObservedNearJoin.lean#L47)

Definition

```lean
def on_pair (K : X → X → X → Prop) (e f a b : X) :=
  (∀ u, ∃ x, on_match K e f a b x u) ∧
  ∀ x y, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b y v ∧
    (Links K x y ↔ Links K u v)
```

### [on_pin](ObservedNearJoin.lean#L41)

Definition

```lean
def on_pin (K : X → X → X → Prop) (e f : X) :=
  ∀ u v, on_match K e f e f u v → SameRow (Links K) u v
```

### [on_reaches](ObservedNearJoin.lean#L87)

Theorem

```lean
theorem on_reaches (pin : on_pin K e f) (q : on_pair K e f a b) (a' : Aligned L a x) :
    lr_reaches K e x
```

### [on_total](ObservedNearJoin.lean#L52)

Theorem

```lean
theorem on_total (q : on_pair K e f a b) (x : X) :
    ∃ u, on_match K e f a b x u
```

## ObservedNearSight

### [on_marks](ObservedNearSight.lean#L63)

Theorem

```lean
theorem on_marks (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (ex : Links K e x) (cov : AxisCover K e o)
    (h : on_sight K e f) : on_pin K e f
```

### [on_right](ObservedNearSight.lean#L47)

Theorem

```lean
theorem on_right (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (ex : Links K e x) (h : on_sight K e f)
    (az : Aligned L f z) : Origin L z ∨ Partner K f z
```

### [on_sight](ObservedNearSight.lean#L42)

Definition

```lean
def on_sight (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Origin (Links K) x ∨ ∃ u, (Partner K e u ∨ Partner K f u) ∧ Links K x u
```

### [on_sight_of](ObservedNearSight.lean#L78)

Theorem

```lean
theorem on_sight_of (r : ReturnsAt K e f o) : on_sight K e f
```

## ObservedNearPatch

### [on_expand](ObservedNearPatch.lean#L66)

Theorem

```lean
theorem on_expand (h : on_sight K e f) (ex : Links K e t) (q : on_patch K e f a b) :
    on_pair K e f a b
```

### [on_localize](ObservedNearPatch.lean#L57)

Theorem

```lean
theorem on_localize (h : on_sight K e f) (z : X) : Origin L z ∨
    ∃ U V u, LinkedPair K U V ∧ U u z ∧ (Links K e u ∨ Links K f u)
```

### [on_patch](ObservedNearPatch.lean#L44)

Definition

```lean
def on_patch (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ Links K f x →
    (∃ y, on_match K e f a b y x) ∧
    ∀ z, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b z v ∧
      (Links K x z ↔ Links K u v)
```

### [on_silent](ObservedNearPatch.lean#L50)

Theorem

```lean
theorem on_silent (hx : Origin L x) (hu : Origin L u) :
    on_match K e f a b x u
```

## ObservedNearSplit

### [on_mixed](ObservedNearSplit.lean#L72)

Definition

```lean
def on_mixed (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → (∃ t, Partner K f t ∧ Links K x t) →
    ∃ a b, Aligned (Links K) a x ∧ on_patch K e f a b
```

### [on_near](ObservedNearSplit.lean#L76)

Theorem

```lean
theorem on_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (view : on_sight K e f) (test : on_mixed K e f) :
    lg_near K e
```

### [on_split](ObservedNearSplit.lean#L43)

Theorem

```lean
theorem on_split (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (view : on_sight K e f)
    (ex : Links K e x) : Aligned L e x ∨ ∃ a, Partner K f a ∧ Links K x a
```

## ObservedNearReturn

### [on_exact](ObservedNearReturn.lean#L86)

Theorem

```lean
theorem on_exact : cl_datum K ↔
    ∃ e f o x, OrbitEquation K e f o ∧ lg_repeat K e o ∧ Origin L o ∧ Links K e x ∧
      on_sight K e f ∧ on_mixed K e f
```

### [on_iff](ObservedNearReturn.lean#L67)

Theorem

```lean
theorem on_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    lg_near K e ↔ Origin L o ∧ on_sight K e f ∧ on_mixed K e f
```

### [on_mixed_of](ObservedNearReturn.lean#L52)

Theorem

```lean
theorem on_mixed_of (near : lg_near K e) (f : X) : on_mixed K e f
```

### [on_restrict](ObservedNearReturn.lean#L40)

Theorem

```lean
theorem on_restrict (c : Coupled K D) (ae : D a e) (bf : D b f) :
    on_patch K e f a b
```

### [on_select](ObservedNearReturn.lean#L77)

Theorem

```lean
theorem on_select (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (ho : Origin L o) (ex : Links K e x)
    (view : on_sight K e f) (test : on_mixed K e f) :
    ∃ i, Partner K f i ∧ pp_input K e i o
```

### [on_sight_change](ObservedNearReturn.lean#L59)

Theorem

```lean
theorem on_sight_change (p : Partner K f i) (h : on_sight K e i) : on_sight K e f
```

## ObservedNearVertical

### [on_probe](ObservedNearVertical.lean#L70)

Theorem

```lean
theorem on_probe (g : OrbitEquation K e f o) (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t
```

### [on_reduce](ObservedNearVertical.lean#L80)

Theorem

```lean
theorem on_reduce (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t) (x : X) :
    x=o ∨ ∃ M N y, LinkedPair K M N ∧ M y x ∧ (Links K e y ∨ y=f)
```

### [on_vertical](ObservedNearVertical.lean#L42)

Definition

```lean
def on_vertical (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Same (Links K) e o x → x=o ∨ Partner K f x
```

### [on_vertical_of](ObservedNearVertical.lean#L45)

Theorem

```lean
theorem on_vertical_of (r : ReturnsAt K e f o) : on_vertical K e f o
```

### [on_vpin](ObservedNearVertical.lean#L57)

Theorem

```lean
theorem on_vpin (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (vt : on_vertical K e f o) :
    on_pin K e f
```

### [on_zero](ObservedNearVertical.lean#L48)

Theorem

```lean
theorem on_zero (ho : Origin L o) (cov : AxisCover K e o)
    (s : Productive K e f o) (a : Aligned L f x) : Same L e o x
```

## ObservedNearSingle

### [on_one_iff](ObservedNearSingle.lean#L79)

Theorem

```lean
theorem on_one_iff : cl_datum K ↔
    ∃ e f o t, OrbitEquation K e f o ∧ lg_repeat K e o ∧ Origin L o ∧ Links K e t ∧
      on_vertical K e f o ∧
      ∀ x, Links K e x → ∃ a b, Aligned L a x ∧ on_single K e f a b
```

### [on_single](ObservedNearSingle.lean#L41)

Definition

```lean
def on_single (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ x=f →
    (∃ y, on_match K e f a b y x) ∧
    ∀ z, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b z v ∧
      (Links K x z ↔ Links K u v)
```

### [on_single_near](ObservedNearSingle.lean#L68)

Theorem

```lean
theorem on_single_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o)
    (test : ∀ x, Links K e x → ∃ a b, Aligned L a x ∧ on_single K e f a b) :
    lg_near K e
```

### [on_spread](ObservedNearSingle.lean#L47)

Theorem

```lean
theorem on_spread (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t)
    (q : on_single K e f a b) : on_pair K e f a b
```

## ObservedNearEntry

### [on_contact](ObservedNearEntry.lean#L42)

Theorem

```lean
theorem on_contact (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (view : on_sight K e f) :
    ∃ x, Links K e x
```

### [on_datum](ObservedNearEntry.lean#L71)

Theorem

```lean
theorem on_datum : cl_datum K ↔
    (∃ a b : X, a≠b) ∧ (∃ z, Origin L z) ∧
      ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧
        on_sight K e f ∧ on_mixed K e f
```

### [on_repeat](ObservedNearEntry.lean#L62)

Theorem

```lean
theorem on_repeat (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (many : ∃ a b : X, a≠b) (ho : Origin L o)
    (view : on_sight K e f) (test : on_mixed K e f) :
    (∃ x, Links K e x ∧ e≠x) ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ pp_input K e i o
```

### [on_start](ObservedNearEntry.lean#L50)

Theorem

```lean
theorem on_start (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ho : Origin L o)
    (view : on_sight K e f) (test : on_mixed K e f) :
    (∃ x, Links K e x ∧ e≠x) ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

## ObservedBase

### [ob_frame](ObservedBase.lean#L53)

Definition

```lean
def ob_frame (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ AxisCover K e o ∧ Origin (Links K) o ∧ (¬ Origin (Links K) e) ∧
    ∀ x y, Links K x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [ob_incidence](ObservedBase.lean#L38)

Theorem

```lean
theorem ob_incidence (g : OrbitEquation K e f o) (edge : Links K x y) :
    ∃ a, Links K e a ∧ Radial L e a
```

### [ob_rows](ObservedBase.lean#L75)

Theorem

```lean
theorem ob_rows (q : ob_frame K e f o)
    (pin : ∀ i, Partner K f i → ReturnsAt K e i o → SameRow L x y) : SameRow L x y
```

### [ob_slide](ObservedBase.lean#L86)

Theorem

```lean
theorem ob_slide (pi : Partner K f i) (m : Slide L f M) : Slide L i M
```

### [ob_start](ObservedBase.lean#L57)

Theorem

```lean
theorem ob_start (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) : ob_frame K e f o
```

### [ob_weak](ObservedBase.lean#L66)

Theorem

```lean
theorem ob_weak (q : ob_frame K e f o) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [ob_zero](ObservedBase.lean#L70)

Theorem

```lean
theorem ob_zero (q : ob_frame K e f o) (z : Origin L x) : x=o
```

## ObservedMinus

### [ob_cancel](ObservedMinus.lean#L55)

Theorem

```lean
theorem ob_cancel (r : ReturnsAt K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o)
    (m : LinkedPair K D N) (ex : D e x) (vw : D v w)
    (step : PointShift L o v w t) : t=o
```

### [ob_clear](ObservedMinus.lean#L75)

Theorem

```lean
theorem ob_clear (q : ob_frame K e f o) (s : Productive K e f o)
    (nk : ¬ Origin L k) (a : AlongPencil L k D) (ov : D o v) :
    JointColumn K o v v o
```

### [ob_minus](ObservedMinus.lean#L38)

Theorem

```lean
theorem ob_minus (q : ob_frame K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o) :
    Partner K e x
```

## ObservedClock

### [ob_change](ObservedClock.lean#L98)

Theorem

```lean
theorem ob_change (q : ob_frame K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v) (different : h≠e) : v≠y
```

### [ob_clock](ObservedClock.lean#L50)

Theorem

```lean
theorem ob_clock (q : ob_frame K e f o) (tick : JointEntry K e f o e e h)
    (stop : JointStop K e f o t) (path : JointTrack K e f o a h z t) :
    t≠e ∧ h≠e ∧ h≠o
```

### [ob_first](ObservedClock.lean#L76)

Theorem

```lean
theorem ob_first (path : JointTrack K e f o a h z t) (ne : t≠e) :
    ∃ b, JointPanel K e f o e h b e
```

### [ob_height](ObservedClock.lean#L85)

Theorem

```lean
theorem ob_height (r : ReturnsAt K e i o) (fi : Partner K f i) :
    ∃ d, Grid L e i o d f ∧ ¬ Origin L d ∧ ¬ Origin L f
```

### [ob_strict](ObservedClock.lean#L37)

Theorem

```lean
theorem ob_strict (q : ob_frame K e f o) (a : X) : ¬ K a a a
```

## ObservedShift

### [ob_along](ObservedShift.lean#L38)

Theorem

```lean
theorem ob_along (q : ob_frame K e f o) (sy : Same L e o y)
    (c : JointColumn K o x y z) : Same L e x z
```

### [ob_rescale](ObservedShift.lean#L79)

Theorem

```lean
theorem ob_rescale (q : ob_frame K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (m : LinkedPair K M N) (eh : M e h) (vu : M v u) : SameRow L u y
```

### [ob_shift](ObservedShift.lean#L50)

Theorem

```lean
theorem ob_shift (q : ob_frame K e f o) (gx : Grid L e f e o x)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (path : JointPath K o x y u v) (different : h≠e) :
    ∃ k D, ¬ Origin L k ∧ AlongPencil L k D ∧ D o y
```

## ObservedZero

### [ob_path](ObservedZero.lean#L75)

Theorem

```lean
theorem ob_path (q : ob_frame K e f o) (cv : JointColumn K o v v o) (a : X) :
    JointPath K o a o o v
```

### [ob_pull](ObservedZero.lean#L38)

Theorem

```lean
theorem ob_pull (q : ob_frame K e f o) (s : Productive K e f o)
    (m : LinkedPair K M N) (vu : M v u) (row : SameRow L u y)
    (nk : ¬ Origin L k) (d : AlongPencil L k D) (oy : D o y) :
    JointColumn K o v v o
```

### [ob_track](ObservedZero.lean#L85)

Theorem

```lean
theorem ob_track (q : ob_frame K e f o) (s : Productive K e f o)
    (tick : JointEntry K e f o e e h) (stop : JointStop K e f o t)
    (path : JointTrack K e f o a h z t) : JointTrack K e f o o h o t
```

### [ob_vertical](ObservedZero.lean#L62)

Theorem

```lean
theorem ob_vertical (q : ob_frame K e f o) (s : Productive K e f o)
    (tick : JointEntry K e f o e e h) (stop : JointStop K e f o t)
    (path : JointTrack K e f o a h z t) :
    ∃ v, Grid L e f o e v ∧ JointColumn K o v v o
```

## ObservedPole

### [ob_active](ObservedPole.lean#L84)

Theorem

```lean
theorem ob_active (seen : ob_occurs K x) : Seed.Populated K
```

### [ob_address](ObservedPole.lean#L78)

Theorem

```lean
theorem ob_address (g : OrbitEquation K e f o) (seen : ob_occurs K x) : Address K e x
```

### [ob_observe](ObservedPole.lean#L69)

Theorem

```lean
theorem ob_observe (q : ob_frame K e f o) (pop : Seed.Populated K)
    (addr : ∀ x, Address K e x) : ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [ob_occurs](ObservedPole.lean#L75)

Definition

```lean
def ob_occurs (K : X → X → X → Prop) (x : X) :=
  ∃ y z, K x y z ∨ K y x z ∨ K y z x
```

### [ob_pole](ObservedPole.lean#L39)

Theorem

```lean
theorem ob_pole (q : ob_frame K e f o) (pop : Seed.Populated K) :
    ∃ x, Partner K e x ∧ K x e o
```

### [ob_supported](ObservedPole.lean#L90)

Theorem

```lean
theorem ob_supported (q : ob_frame K e f o) (occ : ∀ x, ob_occurs K x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

## ObservedGrowth

### [ob_all](ObservedGrowth.lean#L68)

Theorem

```lean
theorem ob_all (r : ReturnsAt K e f o) (x : X) : ob_occurs K x
```

### [ob_exact](ObservedGrowth.lean#L72)

Theorem

```lean
theorem ob_exact :
    cl_datum K ↔ (∀ x, ob_occurs K x) ∧ (∃ a b : X, a≠b) ∧
      ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e
```

### [ob_growth](ObservedGrowth.lean#L87)

Theorem

```lean
theorem ob_growth :
    cl_datum K ↔ ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      ∀ x, ∃ y, Growth.Step K (fun z => z=x) y ∧ y≠x
```

### [ob_iff](ObservedGrowth.lean#L38)

Theorem

```lean
theorem ob_iff (q : ob_frame K e f o) (pop : Seed.Populated K) :
    ((∀ x, Address K e x) ↔ (∀ x, ob_occurs K x)) ∧
    ((∀ x, ob_occurs K x) ↔ (∀ x, ∃ z, K x e z)) ∧
    ((∀ x, ob_occurs K x) ↔ (∃ i, Partner K f i ∧ ReturnsAt K e i o)) ∧
    ((∀ x, ob_occurs K x) ↔ (∃ a b, Links K a b))
```

### [ob_select](ObservedGrowth.lean#L62)

Theorem

```lean
theorem ob_select (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (occ : ∀ x, ob_occurs K x) :
    ∃ i, Partner K f i ∧ pp_input K e i o
```

## ObservedMotion

### [ob_diagonal](ObservedMotion.lean#L39)

Theorem

```lean
theorem ob_diagonal (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    ∃ t, K e e t
```

### [ob_missed](ObservedMotion.lean#L83)

Theorem

```lean
theorem ob_missed (r : ReturnsAt K e f o) : ¬ K e e e
```

### [ob_motion](ObservedMotion.lean#L51)

Theorem

```lean
theorem ob_motion (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    K e e e ∨ ∃ z, Origin L z
```

### [ob_recover](ObservedMotion.lean#L95)

Theorem

```lean
theorem ob_recover (test : ob_tests K e f o) (occ : ∀ x, ob_occurs K x) :
    Origin L o ∧ e≠o ∧ ∃ i, Partner K f i ∧ pp_input K e i o
```

### [ob_silent](ObservedMotion.lean#L71)

Theorem

```lean
theorem ob_silent (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (pop : Seed.Populated K) (miss : ¬ K e e e) :
    (∃ a b : X, a≠b) ∧ Origin L o ∧ ¬ Origin L e ∧ e≠o
```

### [ob_tests](ObservedMotion.lean#L90)

Definition

```lean
def ob_tests (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ lg_repeat K e o ∧ ¬ K e e e ∧
    on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b
```

## ObservedCarrier

### [ob_check](ObservedCarrier.lean#L38)

Theorem

```lean
theorem ob_check (h : pp_input K e f o) : ob_tests K e f o
```

### [ob_datum](ObservedCarrier.lean#L54)

Definition

```lean
def ob_datum (K : X → X → X → Prop) :=
  (∀ x, ob_occurs K x) ∧ ∃ e f o, ob_tests K e f o
```

### [ob_equivalent](ObservedCarrier.lean#L57)

Theorem

```lean
theorem ob_equivalent : ob_datum K ↔ cl_datum K
```

### [ob_intrinsic](ObservedCarrier.lean#L84)

Theorem

```lean
theorem ob_intrinsic :
    cl_datum (ob_table K) ↔ ∃ e f o, ob_tests (ob_table K) e f o
```

### [ob_lift](ObservedCarrier.lean#L71)

Theorem

```lean
theorem ob_lift (h : K a b c) :
    ∃ x y z, ob_table K x y z ∧ x.val=a ∧ y.val=b ∧ z.val=c
```

### [ob_present](ObservedCarrier.lean#L91)

Theorem

```lean
theorem ob_present {Y : Type} (j : Y → X)
    (names : ∀ x, ob_occurs K x ↔ ∃ a, j a=x) :
    let T := fun a b c => K (j a) (j b) (j c)
    cl_datum T ↔ ∃ e f o, ob_tests T e f o
```

### [ob_support](ObservedCarrier.lean#L75)

Theorem

```lean
theorem ob_support (K : X → X → X → Prop) (x : Subtype (ob_occurs K)) :
    ob_occurs (ob_table K) x
```

### [ob_table](ObservedCarrier.lean#L68)

Definition

```lean
def ob_table (K : X → X → X → Prop) (a b c : Subtype (ob_occurs K)) :=
  K a.val b.val c.val
```

## ObservedContrast

### [ob_blank](ObservedContrast.lean#L63)

Theorem

```lean
theorem ob_blank (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (blank : Origin L e) : ob_flat K e
```

### [ob_contrast](ObservedContrast.lean#L88)

Theorem

```lean
theorem ob_contrast (r : ReturnsAt K e f o) : ¬ ∃ a, ob_flat K a
```

### [ob_flat](ObservedContrast.lean#L38)

Definition

```lean
def ob_flat (K : X → X → X → Prop) (a : X) :=
  ∀ x y z, K x y z → K x y a
```

### [ob_still](ObservedContrast.lean#L43)

Theorem

```lean
theorem ob_still (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    ob_flat K e ∨ ∃ z, Origin L z
```

### [ob_unfreeze](ObservedContrast.lean#L76)

Theorem

```lean
theorem ob_unfreeze (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (pop : Seed.Populated K) (sep : ¬ ob_flat K e) :
    Origin L o ∧ ¬ Origin L e ∧ e≠o
```

## ObservedRule

### [ob_full](ObservedRule.lean#L78)

Theorem

```lean
theorem ob_full : cl_datum K ↔ (∀ x, ob_occurs K x) ∧ ob_rule K
```

### [ob_local](ObservedRule.lean#L38)

Definition

```lean
def ob_local (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ lg_repeat K e o ∧ on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b
```

### [ob_local_return](ObservedRule.lean#L46)

Theorem

```lean
theorem ob_local_return (h : ob_local K e f o) (occ : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) :
    Origin L o ∧ e≠o ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ pp_input K e i o
```

### [ob_one](ObservedRule.lean#L57)

Theorem

```lean
theorem ob_one (h : ob_local K e f o) (occ : ∀ x, ob_occurs K x) :
    ((¬ ∃ a, ob_flat K a) ↔ ¬ ob_flat K e) ∧
    ((¬ ob_flat K e) ↔ ¬ K e e e) ∧
    ((¬ K e e e) ↔ ∃ i, Partner K f i ∧ pp_input K e i o)
```

### [ob_only](ObservedRule.lean#L89)

Theorem

```lean
theorem ob_only (K : X → X → X → Prop) :
    cl_datum (ob_table K) ↔ ob_rule (ob_table K)
```

### [ob_rule](ObservedRule.lean#L43)

Definition

```lean
def ob_rule (K : X → X → X → Prop) :=
  (¬ ∃ z, ob_flat K z) ∧ ∃ e f o, ob_local K e f o
```

### [ob_solution](ObservedRule.lean#L95)

Theorem

```lean
theorem ob_solution (h : ob_rule (ob_table K)) :
    let A := ob_table K
    (∀ x y, ∃ z, A x y z ∧ ∀ v, A x y v → v=z) ∧
    (∀ x, ∃ y, A x x y ∧ y≠x) ∧
    (∀ S, Batch S → (∃ a, S a) → ∃ T, cl_larger A S T) ∧
    (∀ S : Subtype (ob_occurs K) → Prop,
      (∀ x, st_step A S x ↔ S x) ↔ (∀ x, S x → ∀ y, S y))
```

## ObservedRepeat

### [ob_frame_of](ObservedRepeat.lean#L60)

Theorem

```lean
theorem ob_frame_of (h : ob_plain K e f o) (part : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) : ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [ob_ordinary](ObservedRepeat.lean#L67)

Theorem

```lean
theorem ob_ordinary :
    WholeComparison K ↔ (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧
      ∃ e f o, ob_plain K e f o
```

### [ob_plain](ObservedRepeat.lean#L38)

Definition

```lean
def ob_plain (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ pp_axis K e o ∧ on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b
```

### [ob_plain_of](ObservedRepeat.lean#L45)

Theorem

```lean
theorem ob_plain_of (r : ReturnsAt K e f o) : ob_plain K e f o
```

### [ob_repeat](ObservedRepeat.lean#L81)

Theorem

```lean
theorem ob_repeat (h : ob_plain K e f o) (part : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o ∧
      (lg_repeat K e o ↔ cl_datum K) ∧
      (∀ y v, ¬ Origin L y → SameProbes L y y v y → ¬ SameRow L v y →
        (lg_repeat K e o ↔ st_turn K y v ∧
          ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e i x (n+n+1) (m+m) w))
```

### [ob_simple](ObservedRepeat.lean#L42)

Theorem

```lean
theorem ob_simple (h : ob_local K e f o) : ob_plain K e f o
```

## ObservedExamples

### [ob_failure](ObservedExamples.lean#L55)

Theorem

```lean
theorem ob_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      ¬ ∃ a b c, ob_local K a b c
```

### [ob_real](ObservedExamples.lean#L63)

Theorem

```lean
theorem ob_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) ∧ ¬ ∃ a b c, ob_local K a b c
```

### [ob_singleton](ObservedExamples.lean#L36)

Theorem

```lean
theorem ob_singleton :
    let K := fun (_ _ _ : Unit) => True
    (∀ x, ob_occurs K x) ∧ (∃ e f o, ob_local K e f o) ∧
      (∃ z, ob_flat K z) ∧ ¬ cl_datum K
```

### [ob_skew](ObservedExamples.lean#L77)

Theorem

```lean
theorem ob_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v) ∧ ¬ ∃ a b c, ob_local K a b c
```

## ObservedOperators

### [ob_operators](ObservedOperators.lean#L44)

Theorem

```lean
theorem ob_operators (h : ob_local K e f o) (part : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) :
    ∃ j, Partner K f j ∧ ∃ (r : ReturnsAt K e j o) (v : X),
    SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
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

## ObservedFour

### [ob_compare](ObservedFour.lean#L59)

Theorem

```lean
theorem ob_compare (r : ReturnsAt K e f o) (c : Bool) {x a y b : W} {v : V}
    (pos : eqc (joint_positive r.spine a y)
      (cond c (neg r.spine (joint_positive r.spine x b)) (joint_positive r.spine x b)))
    (same : ordered_eq3 b (joint_generator r.spine c v y)) :
    eqc (joint_positive r.spine a y)
      (joint_positive r.spine (joint_generator r.spine c v x) y)
```

### [ob_four](ObservedFour.lean#L75)

Theorem

```lean
theorem ob_four (r : ReturnsAt K e f o) (c : Bool) {D : W → W → Prop} {b d j : W}
    (base : D (E,Z r.spine,Z r.spine) b)
    (left : D (Z r.spine,E,Z r.spine) d)
    (right : D (Z r.spine,Z r.spine,E) j) :
    let p := r.spine
    let z := Z p
    let T := (E,z,z)
    let U := (z,E,z)
    let F := (z,z,E)
    let P := joint_positive p
    let N := joint_negative p
    let pos := fun x a y w => eqc (P a y) (cond c (neg p (P x w)) (P x w))
    let hyp := fun x a y w => eqc (N a y) (cond c (N x w) (neg p (N x w)))
    ((∀ x a, D x a → pos x a T b ∧ pos x a U d ∧ pos x a F j) ∧
      hyp T b T b ∧ hyp U d U d ∧ hyp U d F j ∧ hyp F j F j) ↔
    (∀ x a, D x a → ordered_eq3 a (joint_generator p c b.2 x)) ∧
      ∀ x a y w, D x a → D y w → joint_read p c x a y w
```

### [ob_last](ObservedFour.lean#L45)

Theorem

```lean
theorem ob_last (r : ReturnsAt K e f o) (d : W)
    (h : eqc d.2.2 (Z r.spine)) :
    eqc (joint_positive r.spine (Z r.spine,Z r.spine,E) d) (Z r.spine)
```

## ObservedSymmetry

### [ob_changed](ObservedSymmetry.lean#L66)

Theorem

```lean
theorem ob_changed (test : ob_local K e f o) (part : ∀ x, ob_occurs K x)
    (change : ¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) :
    ∃ i, Partner K f i ∧ pp_input K e i o ∧ e≠i ∧
      ∃ D, Transport K D ∧ D e i ∧ D i e
```

### [ob_consumed](ObservedSymmetry.lean#L39)

Theorem

```lean
theorem ob_consumed (g : OrbitEquation K e f o) (pop : Seed.Populated K)
    (change : ¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) :
    ∃ z, Origin L z
```

### [ob_exchange](ObservedSymmetry.lean#L53)

Theorem

```lean
theorem ob_exchange (r : ReturnsAt K e f o) :
    e≠f ∧ ∃ D, Transport K D ∧ D e f ∧ D f e
```

### [ob_moving](ObservedSymmetry.lean#L102)

Theorem

```lean
theorem ob_moving (K : X → X → X → Prop) :
    let A := ob_table K
    cl_datum A ↔ (∃ D x y, Transport A D ∧ D x y ∧ x≠y) ∧
      ∃ e f o, ob_local A e f o
```

### [ob_symmetry](ObservedSymmetry.lean#L84)

Theorem

```lean
theorem ob_symmetry (h : ob_local K e f o) (part : ∀ x, ob_occurs K x) :
    ((¬ ∃ a, ob_flat K a) ↔ ∃ D x y, Transport K D ∧ D x y ∧ x≠y) ∧
    ((¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) ↔ ¬ ∃ a, ob_flat K a)
```

## ObservedEntry

### [ob_exists](ObservedEntry.lean#L63)

Theorem

```lean
theorem ob_exists :
    ∃ (X : Type) (K : X → X → X → Prop), (∀ x, ob_occurs K x) ∧ ob_rule K ∧
      (∀ n, fold_record K n (ob_rule K)) ∧
      ∃ e f o, ob_local K e f o ∧ ¬ K e e e ∧
        ∃ v, SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
          st_turn K e v ∧ ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e f x (n+n+1) (m+m) w
```

### [ob_record](ObservedEntry.lean#L37)

Theorem

```lean
theorem ob_record (n : Nat) :
    let R := fold_record K n
    ((∀ x, ob_occurs K x) ∧ ob_rule K) ↔
      R (∀ x, ob_occurs K x) ∧ R (ob_rule K) ∧
      R (cl_datum K ↔ (∀ x, ob_occurs K x) ∧ ob_rule K) ∧
      R (∃ e f o, pp_input K e f o) ∧
      R (∃ D x y, Transport K D ∧ D x y ∧ D y x ∧ x≠y) ∧
      R (∃ y v, SameProbes (Links K) y y v y ∧ ¬ SameRow (Links K) v y ∧ st_turn K y v) ∧
      R (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```
