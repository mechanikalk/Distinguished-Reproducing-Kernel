# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [relational-audit.json](relational-audit.json).

## RelationalRead

### [rl_address](RelationalRead.lean#L64)

Theorem

```lean
theorem rl_address (g : Agree K (JointRead K e f o)) (seen : ob_occurs K x) : Address K e x
```

### [rl_lift](RelationalRead.lean#L84)

Theorem

```lean
theorem rl_lift (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (m : rl_pair L M N) : LinkedPair K M N
```

### [rl_old](RelationalRead.lean#L41)

Theorem

```lean
theorem rl_old (r : ReturnsAt K e f o) (m : LinkedPair K M N) : rl_pair L M N
```

### [rl_pair](RelationalRead.lean#L37)

Definition

```lean
def rl_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v ∧ SameProbes Q y x v u
```

### [rl_probes](RelationalRead.lean#L44)

Theorem

```lean
theorem rl_probes (same : SameProbes L x y u v) (m : LinkedPair K M N) :
    ProbeHit L M x y ↔ ProbeHit L M u v
```

### [rl_read](RelationalRead.lean#L48)

Theorem

```lean
theorem rl_read (s : SameProbes L x y u v) :
    SymmetryPairing K e x y a ↔ SymmetryPairing K e u v a
```

### [rl_rows](RelationalRead.lean#L88)

Theorem

```lean
theorem rl_rows (g : Agree K (JointRead K e f o)) : Transport K (SameRow L)
```

### [rl_transfer](RelationalRead.lean#L72)

Theorem

```lean
theorem rl_transfer (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (s : SameProbes L x y u v) : ∀ z, K x y z ↔ K u v z
```

## RelationalRound

### [rl_axes](RelationalRound.lean#L105)

Theorem

```lean
theorem rl_axes (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ne : ¬ Origin L e) : AxisOrbit K e o
```

### [rl_axes_from](RelationalRound.lean#L85)

Theorem

```lean
theorem rl_axes_from
    (rad : ∀ {a}, Radial L e a → a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a)
    (ho : Origin L o) (ne : ¬ Origin L e) : AxisOrbit K e o
```

### [rl_axis](RelationalRound.lean#L74)

Theorem

```lean
theorem rl_axis (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ra : Radial L e a) :
    a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a
```

### [rl_more](RelationalRound.lean#L53)

Theorem

```lean
theorem rl_more (m : rl_pair L M N) :
    rl_pair L (fun x y => ∃ v, M x v ∧ SameRow L v y) N
```

### [rl_round](RelationalRound.lean#L38)

Definition

```lean
def rl_round (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ z, ∀ b,
    (∃ M N, rl_pair Q M N ∧ M e z ∧ M z b) ↔ b=a
```

### [rl_round_of](RelationalRound.lean#L42)

Theorem

```lean
theorem rl_round_of (r : ReturnsAt K e f o) (rep : lg_repeat K e o) : rl_round L e o
```

## RelationalTrial

### [rl_marks](RelationalTrial.lean#L64)

Theorem

```lean
theorem rl_marks (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (m : Transport K D) (xy : D x y) (ne : x≠y) :
    Origin L o ∧ ¬ Origin L e ∧ AxisOrbit K e o
```

### [rl_motion](RelationalTrial.lean#L36)

Theorem

```lean
theorem rl_motion (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (m : Coupled K D) : Transport K D
```

### [rl_productive](RelationalTrial.lean#L57)

Theorem

```lean
theorem rl_productive (g : Agree K (JointRead K e f o))
    (part : ∀ x, ob_occurs K x) : Productive K e f o
```

### [rl_scan](RelationalTrial.lean#L47)

Theorem

```lean
theorem rl_scan (s : Productive K e f o)
    (m : Transport K D) (xy : D x y) (ne : x≠y) :
    ∃ z, Origin L z
```

### [rl_trial](RelationalTrial.lean#L94)

Theorem

```lean
theorem rl_trial (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    Trial K e f o ∧ ¬ Origin L e
```

## RelationalRestore

### [rl_close](RelationalRestore.lean#L67)

Theorem

```lean
theorem rl_close (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : rl_detect L e f) (w : Trial K e f o)
    (ne : ¬ Origin L e) : pp_input K e f o
```

### [rl_detect](RelationalRestore.lean#L38)

Definition

```lean
def rl_detect (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y
```

### [rl_observed](RelationalRestore.lean#L55)

Theorem

```lean
theorem rl_observed (g : Agree K (JointRead K e f o)) (w : Trial K e f o)
    (site : WeakSite L e f o) (p : Spine L e f o) :
    Observed L K e f o
```

### [rl_restore](RelationalRestore.lean#L77)

Theorem

```lean
theorem rl_restore (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : rl_detect L e f)
    (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ pp_input K e f o
```

### [rl_roots](RelationalRestore.lean#L41)

Theorem

```lean
theorem rl_roots (rep : rl_round L e o) (ho : Origin L o) : pr_repeat L e
```

### [rl_site](RelationalRestore.lean#L47)

Theorem

```lean
theorem rl_site (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (w : Trial K e f o) (ne : ¬ Origin L e) :
    WeakSite L e f o ∧ Spine L e f o
```

## RelationalTranslate

### [rl_separates](RelationalTranslate.lean#L55)

Theorem

```lean
theorem rl_separates (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (orient : Orient K e) (s : Productive K e f o) (det : Detects L e f) :
    rl_detect L e f
```

### [rl_silent](RelationalTranslate.lean#L65)

Theorem

```lean
theorem rl_silent (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : Detects L e f)
    (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    pp_input K e f o
```

### [rl_translate](RelationalTranslate.lean#L38)

Theorem

```lean
theorem rl_translate (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (orient : Orient K e) (m : Generation.Parallel L M) (me : M o e) (x : X) :
    ∃ T, Generation.Parallel L T ∧ T o x
```

## RelationalTransverse

### [rl_orient](RelationalTransverse.lean#L36)

Theorem

```lean
theorem rl_orient (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (sweep : RawOrient K e) : Orient K e
```

### [rl_setup](RelationalTransverse.lean#L45)

Theorem

```lean
theorem rl_setup (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D
```

## RelationalSelect

### [rl_get_trial](RelationalSelect.lean#L61)

Theorem

```lean
theorem rl_get_trial (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) (et : L e t) (pt : Partner K e t) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Agree K (JointRead K e i o) ∧ rl_detect L e i
```

### [rl_reframe](RelationalSelect.lean#L38)

Theorem

```lean
theorem rl_reframe (g : Agree K (JointRead K e i o)) (s : Productive K e i o)
    (ne : ¬ Origin L e) (addr : ∀ x, Address K e x)
    (joint : rl_detect L e i)
    (w : Trial K e f o) (pi : Partner K f i) : Agree K (JointRead K e f o)
```

### [rl_select](RelationalSelect.lean#L78)

Theorem

```lean
theorem rl_select (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) (et : L e t) (pt : Partner K e t) :
    ∃ i, Partner K f i ∧ pp_input K e i o
```

## RelationalNearBasis

### [rn_local](RelationalNearBasis.lean#L113)

Theorem

```lean
theorem rn_local (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_vertical K e f o
```

### [rn_lock](RelationalNearBasis.lean#L81)

Theorem

```lean
theorem rn_lock (p : Partner K f a) (xa : Links K x a) (ya : Links K y a) :
    Same L f x y
```

### [rn_tilt](RelationalNearBasis.lean#L42)

Definition

```lean
def rn_tilt (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → Aligned (Links K) e x ∨
    ∃ v, Partner K f v ∧ Links K x v
```

### [rn_vertical](RelationalNearBasis.lean#L94)

Theorem

```lean
theorem rn_vertical (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (view : on_sight K e f) :
    on_vertical K e f o
```

### [rn_watch](RelationalNearBasis.lean#L49)

Theorem

```lean
theorem rn_watch (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_sight K e f
```

## RelationalNearMatrix

### [rn_copy](RelationalNearMatrix.lean#L49)

Theorem

```lean
theorem rn_copy (c : Coupled K D) (ae : D a e) (bf : D b f) :
    rn_matrix K e f a b
```

### [rn_lift](RelationalNearMatrix.lean#L63)

Theorem

```lean
theorem rn_lift (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o)
    (q : rn_matrix K e f a b) : on_single K e f a b
```

### [rn_matrix](RelationalNearMatrix.lean#L43)

Definition

```lean
def rn_matrix (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ x=f →
    (∃ z, on_match K e f a b z x) ∧
    ∀ y, Links K e y ∨ y=f →
      ∃ u v, on_match K e f a b x u ∧ on_match K e f a b y v ∧ on_read K x y u v
```

### [rn_matrix_iff](RelationalNearMatrix.lean#L78)

Theorem

```lean
theorem rn_matrix_iff (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o) :
    rn_matrix K e f a b ↔ on_single K e f a b
```

## RelationalNearEntry

### [rn_back](RelationalNearEntry.lean#L67)

Theorem

```lean
theorem rn_back (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (view : on_sight K e f) (near : lg_near K e) :
    rn_test K e f
```

### [rn_iff](RelationalNearEntry.lean#L83)

Theorem

```lean
theorem rn_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e t) :
    lg_near K e ↔ Origin L o ∧ rn_test K e f
```

### [rn_near](RelationalNearEntry.lean#L51)

Theorem

```lean
theorem rn_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_test K e f) : lg_near K e
```

### [rn_of](RelationalNearEntry.lean#L80)

Theorem

```lean
theorem rn_of (r : ReturnsAt K e f o) : rn_test K e f
```

### [rn_plain](RelationalNearEntry.lean#L92)

Theorem

```lean
theorem rn_plain (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (ho : Origin L o) (ex : Links K e t) (test : rn_test K e f) :
    ob_plain K e f o
```

### [rn_split](RelationalNearEntry.lean#L48)

Theorem

```lean
theorem rn_split (test : rn_test K e f) : rn_tilt K e f
```

### [rn_test](RelationalNearEntry.lean#L43)

Definition

```lean
def rn_test (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → Aligned (Links K) e x ∨
    (∃ t, Partner K f t ∧ Links K x t) ∧
    ∃ a b, Aligned (Links K) a x ∧ rn_matrix K e f a b
```

## RelationalNearPivot

### [rn_decide](RelationalNearPivot.lean#L68)

Theorem

```lean
theorem rn_decide (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (et : Links K e t) (pt : Partner K e t)
    (au : Aligned L e u) (read : on_read K x f u v) :
    (∃ z, Partner K f z ∧ Links K x z) ∨
    (∀ M N, LinkedPair K M N → ¬ ProbeHit L M x f)
```

### [rn_panel](RelationalNearPivot.lean#L44)

Definition

```lean
def rn_panel (K : X → X → X → Prop) (e f x a b : X) :=
  ∀ y, Links K e y ∨ y=f →
    (∃ p, on_match K e f a b p y ∧
      (Aligned (Links K) e y → ∀ w, Links K e w → on_match K e f a b p w → w=y)) ∧
    ∀ z, Links K e z ∨ z=f →
      ∃ u v, on_match K e f a b y u ∧ on_match K e f a b z v ∧
        on_read K y z u v ∧ (y=x → Aligned (Links K) e u)
```

### [rn_pivot](RelationalNearPivot.lean#L54)

Definition

```lean
def rn_pivot (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → ∃ a b, rn_panel K e f x a b
```

### [rn_pivot_tilt](RelationalNearPivot.lean#L93)

Theorem

```lean
theorem rn_pivot_tilt (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : rn_tilt K e f
```

### [rn_strip](RelationalNearPivot.lean#L57)

Theorem

```lean
theorem rn_strip (p : rn_panel K e f x a b) : rn_matrix K e f a b
```

## RelationalNearReturn

### [rn_pivot_back](RelationalNearReturn.lean#L54)

Theorem

```lean
theorem rn_pivot_back (g : OrbitEquation K e f o) (ho : Origin L o)
    (axis : AxisOrbit K e o) (view : on_sight K e f) (near : lg_near K e) :
    rn_pivot K e f
```

### [rn_pivot_iff](RelationalNearReturn.lean#L84)

Theorem

```lean
theorem rn_pivot_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e t) :
    lg_near K e ↔ Origin L o ∧ rn_pivot K e f
```

### [rn_pivot_near](RelationalNearReturn.lean#L42)

Theorem

```lean
theorem rn_pivot_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : lg_near K e
```

### [rn_pivot_of](RelationalNearReturn.lean#L81)

Theorem

```lean
theorem rn_pivot_of (r : ReturnsAt K e f o) : rn_pivot K e f
```

### [rn_pivot_plain](RelationalNearReturn.lean#L93)

Theorem

```lean
theorem rn_pivot_plain (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (ho : Origin L o) (ex : Links K e t) (test : rn_pivot K e f) :
    ob_plain K e f o
```

## RelationalNearRaw

### [rn_raw_decide](RelationalNearRaw.lean#L66)

Theorem

```lean
theorem rn_raw_decide (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o)
    (cov : AxisCover K e o) (et : Links K e t) (pt : Partner K e t)
    (au : Aligned L e u) (read : on_read K x f u v) :
    (∃ z, Partner K f z ∧ Links K x z) ∨
    (∀ M N, LinkedPair K M N → ¬ ProbeHit L M x f)
```

### [rn_raw_pivot_tilt](RelationalNearRaw.lean#L89)

Theorem

```lean
theorem rn_raw_pivot_tilt (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : rn_tilt K e f
```

### [rn_raw_probe](RelationalNearRaw.lean#L58)

Theorem

```lean
theorem rn_raw_probe (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t
```

### [rn_raw_row](RelationalNearRaw.lean#L48)

Theorem

```lean
theorem rn_raw_row (g : Agree K (JointRead K e f o)) (row : SameRow L x y) :
    Partner K x y
```

### [rn_raw_support](RelationalNearRaw.lean#L43)

Theorem

```lean
theorem rn_raw_support (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x) :
    Productive K e f o
```

## RelationalNearView

### [rn_raw_local](RelationalNearView.lean#L85)

Theorem

```lean
theorem rn_raw_local (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_vertical K e f o
```

### [rn_raw_vertical](RelationalNearView.lean#L68)

Theorem

```lean
theorem rn_raw_vertical (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (view : on_sight K e f) :
    on_vertical K e f o
```

### [rn_raw_vpin](RelationalNearView.lean#L91)

Theorem

```lean
theorem rn_raw_vpin (det : rl_detect L e f) (s : Productive K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (vt : on_vertical K e f o) :
    on_pin K e f
```

### [rn_raw_watch](RelationalNearView.lean#L40)

Theorem

```lean
theorem rn_raw_watch (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_sight K e f
```

## RelationalNearLift

### [rn_raw_lift](RelationalNearLift.lean#L52)

Theorem

```lean
theorem rn_raw_lift (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o)
    (q : rn_matrix K e f a b) : on_single K e f a b
```

### [rn_raw_near](RelationalNearLift.lean#L90)

Theorem

```lean
theorem rn_raw_near (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : lg_near K e
```

### [rn_raw_reduce](RelationalNearLift.lean#L40)

Theorem

```lean
theorem rn_raw_reduce (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t) (x : X) :
    x=o ∨ ∃ M N y, LinkedPair K M N ∧ M y x ∧ (Links K e y ∨ y=f)
```

### [rn_raw_spread](RelationalNearLift.lean#L68)

Theorem

```lean
theorem rn_raw_spread (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t)
    (q : on_single K e f a b) : on_pair K e f a b
```

## RelationalNearAxis

### [rn_raw_global](RelationalNearAxis.lean#L56)

Theorem

```lean
theorem rn_raw_global (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (c : Coupled K D) (fu : D f u)
    (pu : Partner K e u) : RawOrient K e
```

### [rn_raw_other](RelationalNearAxis.lean#L82)

Theorem

```lean
theorem rn_raw_other (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (quiet : ∀ a, Partner K e a → ¬ Links K x a) : Aligned (Links K) f x
```

### [rn_raw_second](RelationalNearAxis.lean#L40)

Theorem

```lean
theorem rn_raw_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f
```

### [rn_raw_split](RelationalNearAxis.lean#L109)

Theorem

```lean
theorem rn_raw_split (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    (∃ a, Partner K e a ∧ Links K x a) ∨ Partner K f x
```

## RelationalNearOrient

### [rn_raw_hit](RelationalNearOrient.lean#L40)

Theorem

```lean
theorem rn_raw_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t) (near : lg_near K e) :
    ∃ y, Links K f y
```

### [rn_raw_orient](RelationalNearOrient.lean#L74)

Theorem

```lean
theorem rn_raw_orient (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (ho : Origin L o) (cov : AxisCover K e o)
    (near : lg_near K e) (ex : Links K e x) : RawOrient K e
```

## RelationalSaturate

### [rl_axis_hit](RelationalSaturate.lean#L37)

Theorem

```lean
theorem rl_axis_hit (g : Agree K (JointRead K e f o))
    (xy : Links K x y) : ∃ t, Links K e t
```

### [rl_edge](RelationalSaturate.lean#L48)

Theorem

```lean
theorem rl_edge (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (near : lg_near K e) (xy : L x y) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [rl_recover](RelationalSaturate.lean#L82)

Theorem

```lean
theorem rl_recover (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (joint : rl_detect L e f) (localTest : rn_pivot K e f)
    (ho : Origin L o) (live : ¬ Origin L e) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ ∃ i, Partner K f i ∧ pp_input K e i o
```

### [rl_saturate](RelationalSaturate.lean#L60)

Theorem

```lean
theorem rl_saturate (g : Agree K (JointRead K e f o)) (joint : rl_detect L e f)
    (edge : ∀ x y, L x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o) :
    OrbitEquation K e f o
```

## RelationalPatch

### [rl_all_read](RelationalPatch.lean#L53)

Theorem

```lean
theorem rl_all_read (r : ReturnsAt K e f o) (h : on_read K x y u v) :
    SameProbes L x y u v
```

### [rl_patch](RelationalPatch.lean#L44)

Definition

```lean
def rl_patch (Q : X → X → Prop) (e f : X) :=
  ∀ x, Q e x → ∃ a b, ∀ y, Q e y ∨ y=f →
    (∃ p, SameProbes Q p a y e ∧ SameProbes Q p b y f ∧
      (∀ w, Q e w → rl_seen Q p a w e → rl_seen Q p b w f → SameRow Q w y)) ∧
    ∀ z, Q e z ∨ z=f →
      ∃ u v, SameProbes Q y a u e ∧ SameProbes Q y b u f ∧
        SameProbes Q z a v e ∧ SameProbes Q z b v f ∧ SameProbes Q y z u v ∧
        (y=x → Aligned Q e u)
```

### [rl_patch_of](RelationalPatch.lean#L64)

Theorem

```lean
theorem rl_patch_of (r : ReturnsAt K e f o) : rl_patch L e f
```

### [rl_pivot](RelationalPatch.lean#L82)

Theorem

```lean
theorem rl_pivot (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o) (test : rl_patch L e f) : rn_pivot K e f
```

### [rl_seen](RelationalPatch.lean#L38)

Definition

```lean
def rl_seen (Q : X → X → Prop) (x y u v : X) :=
  ∀ M N, rl_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)
```

## RelationalRow

### [rl_from_zero](RelationalRow.lean#L53)

Theorem

```lean
theorem rl_from_zero (ax : AxisOrbit K e o)
    (sl : Generation.Parallel L M) (oe : M o e) (aa : Aligned L e a) :
    ∃ T, Generation.Parallel L T ∧ T o a
```

### [rl_global](RelationalRow.lean#L64)

Theorem

```lean
theorem rl_global (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (test : rl_patch L e f) : rl_detect L e f
```

### [rl_local_row](RelationalRow.lean#L46)

Theorem

```lean
theorem rl_local_row (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (test : rl_patch L e f) (ex : L e x) (ey : L e y)
    (sx : Same L e x y) (sy : Same L f x y) : SameRow L x y
```

### [rl_move_read](RelationalRow.lean#L36)

Theorem

```lean
theorem rl_move_read (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (p : SameProbes L x a y k) (q : Same L k y w) : rl_seen L x a w k
```

## RelationalCriterion

### [rl_at_origin](RelationalCriterion.lean#L38)

Theorem

```lean
theorem rl_at_origin (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rad : ∀ {a}, Radial L e a → a=o ∨ Partner K e a) (miss : ¬ K e e e) : Origin L o ∧ ¬ Origin L e
```

### [rl_iff](RelationalCriterion.lean#L92)

Theorem

```lean
theorem rl_iff : cl_datum K ↔ (∀ x, ob_occurs K x) ∧ rl_input K
```

### [rl_input](RelationalCriterion.lean#L81)

Definition

```lean
def rl_input (K : X → X → X → Prop) :=
  ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_rule (Links K) e f o
```

### [rl_missed](RelationalCriterion.lean#L72)

Theorem

```lean
theorem rl_missed (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (miss : ¬ K e e e) : Origin L o ∧ ¬ Origin L e
```

### [rl_only](RelationalCriterion.lean#L102)

Theorem

```lean
theorem rl_only (K : X → X → X → Prop) :
    cl_datum (ob_table K) ↔ rl_input (ob_table K)
```

### [rl_rule](RelationalCriterion.lean#L77)

Definition

```lean
def rl_rule (Q : X → X → Prop) (e f o : X) := rl_round Q e o ∧ rl_patch Q e f
```

### [rl_selected](RelationalCriterion.lean#L84)

Theorem

```lean
theorem rl_selected (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (rule : rl_rule L e f o) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ ∃ i, Partner K f i ∧ pp_input K e i o
```

## RelationalOnce

### [rl_once](RelationalOnce.lean#L39)

Definition

```lean
def rl_once (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, rl_pair Q M N ∧
    ∀ b, (∃ t, M e t ∧ SameRow Q t b) ↔ b=a
```

### [rl_once_commute](RelationalOnce.lean#L65)

Theorem

```lean
theorem rl_once_commute (p : Spine Q e f o) (one : rl_once Q e o) : Abelian Q e f
```

### [rl_once_edge](RelationalOnce.lean#L79)

Theorem

```lean
theorem rl_once_edge (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (one : rl_once L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (near : lg_near K e) (xy : L x y) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [rl_once_of](RelationalOnce.lean#L43)

Theorem

```lean
theorem rl_once_of (r : ReturnsAt K e f o) : rl_once L e o
```

### [rl_one_hit](RelationalOnce.lean#L57)

Theorem

```lean
theorem rl_one_hit (one : rl_once Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, rl_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [rl_one_return](RelationalOnce.lean#L91)

Theorem

```lean
theorem rl_one_return (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    OrbitEquation K e f o ∧ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [rl_ordinary](RelationalOnce.lean#L106)

Theorem

```lean
theorem rl_ordinary :
    WholeComparison K ↔ (∀ x, ob_occurs K x) ∧
      ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_once L e o ∧ rl_patch L e f
```

## RelationalTwo

### [rl_history](RelationalTwo.lean#L38)

Theorem

```lean
theorem rl_history (r : ReturnsAt K e f o) :
    rl_round L e o ↔ script_sign_history K
```

### [rl_split](RelationalTwo.lean#L46)

Theorem

```lean
theorem rl_split (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (test : rl_patch L e f) :
    rl_round L e o ↔ rl_once L e o ∧ pr_repeat L e
```

### [rl_two](RelationalTwo.lean#L61)

Theorem

```lean
theorem rl_two (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o ∧ Abelian L e i ∧
      (rl_round L e o ↔ cl_datum K) ∧
      (rl_round L e o ↔ ∀ x, Radial L e x → ∃ y, Times L e i y y x) ∧
      ∃ v, SameProbes L e e v e ∧ ¬ SameRow L v e ∧
        (rl_round L e o ↔ st_turn K e v ∧
          ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e i x (n+n+1) (m+m) w)
```

## RelationalMotion

### [rl_motion_iff](RelationalMotion.lean#L39)

Theorem

```lean
theorem rl_motion_iff (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rule : rl_rule L e f o) :
    (¬ K e e e ↔ ∃ D x y, ProbeSymmetry L D ∧ D x y ∧ x≠y) ∧
    (¬ K e e e ↔ ∃ i, Partner K f i ∧ pp_input K e i o ∧ e≠i ∧
      ∃ D, ProbeSymmetry L D ∧ Transport K D ∧ D e i ∧ D i e)
```

### [rl_moving](RelationalMotion.lean#L65)

Theorem

```lean
theorem rl_moving (K : X → X → X → Prop) :
    let A := ob_table K
    cl_datum A ↔ (∃ D x y, ProbeSymmetry (Links A) D ∧ D x y ∧ x≠y) ∧
      ∃ e f o, Agree A (JointRead A e f o) ∧ rl_rule (Links A) e f o
```

## RelationalOperators

### [rl_operators](RelationalOperators.lean#L43)

Theorem

```lean
theorem rl_operators (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (rule : rl_rule (Links K) e f o) :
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

## RelationalExamples

### [rl_failure](RelationalExamples.lean#L57)

Theorem

```lean
theorem rl_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K
```

### [rl_real](RelationalExamples.lean#L64)

Theorem

```lean
theorem rl_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v)
```

### [rl_singleton](RelationalExamples.lean#L35)

Theorem

```lean
theorem rl_singleton :
    let K := fun (_ _ _ : Unit) => True
    (∀ x, ob_occurs K x) ∧ Agree K (JointRead K () () ()) ∧
      rl_rule (Links K) () () () ∧ K () () () ∧ ¬ cl_datum K
```

### [rl_skew](RelationalExamples.lean#L77)

Theorem

```lean
theorem rl_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v)
```

## RelationalEntry

### [rl_exists](RelationalEntry.lean#L63)

Theorem

```lean
theorem rl_exists :
    ∃ (X : Type) (K : X → X → X → Prop), (∀ x, ob_occurs K x) ∧ rl_input K ∧
      (∀ n, fold_record K n (rl_input K)) ∧
      ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_rule (Links K) e f o ∧
        ∃ v, SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
          st_turn K e v ∧ ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e f x (n+n+1) (m+m) w
```

### [rl_record](RelationalEntry.lean#L37)

Theorem

```lean
theorem rl_record (n : Nat) :
    let R := fold_record K n
    ((∀ x, ob_occurs K x) ∧ rl_input K) ↔
      R (∀ x, ob_occurs K x) ∧ R (rl_input K) ∧
      R (cl_datum K ↔ (∀ x, ob_occurs K x) ∧ rl_input K) ∧
      R (∃ e f o, pp_input K e f o) ∧
      R (∃ D x y, Transport K D ∧ D x y ∧ D y x ∧ x≠y) ∧
      R (∃ y v, SameProbes (Links K) y y v y ∧ ¬ SameRow (Links K) v y ∧ st_turn K y v) ∧
      R (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```
