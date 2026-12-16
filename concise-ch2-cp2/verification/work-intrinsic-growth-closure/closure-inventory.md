# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [closure-audit.json](closure-audit.json).

## ClosureMarkShear

### [cm_column](ClosureMarkShear.lean#L55)

Theorem

```lean
theorem cm_column (p : Spine Q e f o) (xu : cm_scale Q e f d x u)
    (yv : cm_scale Q e f d y v) (zw : cm_scale Q e f d z w)
    (col : AlongColumn Q e x y z) : AlongColumn Q e u v w
```

### [cm_path](ClosureMarkShear.lean#L66)

Theorem

```lean
theorem cm_path (p : Spine Q e f o) (rd : Radial Q e d)
    (xa : cm_scale Q e f d x a) (yb : cm_scale Q e f d y b)
    (uc : cm_scale Q e f d u c) (vz : cm_scale Q e f d v z)
    (path : ShearPath Q e x y u v) : ShearPath Q e a b c z
```

### [cm_scale](ClosureMarkShear.lean#L35)

Definition

```lean
def cm_scale (Q : X → X → Prop) (e f d x y : X) :=
  ∃ a b c, Grid Q e f a b x ∧ Times Q e f b d c ∧ Grid Q e f a c y
```

### [cm_total](ClosureMarkShear.lean#L38)

Theorem

```lean
theorem cm_total (p : Spine Q e f o) (rd : Radial Q e d) (x : X) :
    ∃ y, cm_scale Q e f d x y
```

### [cm_twin](ClosureMarkShear.lean#L45)

Theorem

```lean
theorem cm_twin (p : Spine Q e f o) (xu : cm_scale Q e f d x u)
    (xv : cm_scale Q e f d x v) (y : X) : AlongColumn Q e u y v
```

## ClosureMarkPanel

### [cm_panel](ClosureMarkPanel.lean#L56)

Theorem

```lean
theorem cm_panel (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (a b c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e
```

### [cm_panel_move](ClosureMarkPanel.lean#L34)

Theorem

```lean
theorem cm_panel_move (p : Spine Q e f o) (bd : Times Q e f b d j)
    (ud : Times Q e f u d k) (h : PanelMove Q e f o a b c u) :
    PanelMove Q e f o a j c k
```

### [cm_panel_value](ClosureMarkPanel.lean#L45)

Theorem

```lean
theorem cm_panel_value (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (rb : Radial (Links K) e b) (a c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e
```

### [cm_track](ClosureMarkPanel.lean#L67)

Theorem

```lean
theorem cm_track (p : Spine (Links K) e f o) (w : Trial K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b z t : X) :
    JointTrack K e i o a b z t ↔ JointTrack K e f o a b z t
```

## ClosureMarkTransfer

### [cm_partner_same](ClosureMarkTransfer.lean#L60)

Theorem

```lean
theorem cm_partner_same (pi : Partner K f i) (x y : X) :
    Same (Links K) i x y ↔ Same (Links K) f x y
```

### [cm_read](ClosureMarkTransfer.lean#L36)

Theorem

```lean
theorem cm_read (p : Spine (Links K) e f o) (w : Trial K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (x y z : X) :
    JointRead K e i o x y z ↔ JointRead K e f o x y z
```

### [cm_reframe](ClosureMarkTransfer.lean#L68)

Theorem

```lean
theorem cm_reframe (g : OrbitEquation K e i o) (s : Productive K e i o)
    (ne : ¬ Origin (Links K) e) (addr : ∀ x, Address K e x)
    (w : Trial K e f o) (pi : Partner K f i) : ReturnsAt K e f o
```

### [cm_transfer](ClosureMarkTransfer.lean#L46)

Theorem

```lean
theorem cm_transfer (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (g : OrbitEquation K e i o) : ReturnsAt K e f o
```

## ClosureMarkAxis

### [cm_e_zero](ClosureMarkAxis.lean#L40)

Theorem

```lean
theorem cm_e_zero (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (s : Productive K e f o) : Same (Links K) e o f
```

### [cm_f_live](ClosureMarkAxis.lean#L34)

Theorem

```lean
theorem cm_f_live (ho : Origin (Links K) o) (s : Productive K e f o)
    (et : Links K e t) : ¬ Origin (Links K) f
```

### [cm_hit](ClosureMarkAxis.lean#L60)

Theorem

```lean
theorem cm_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t) (near : lg_near K e) :
    ∃ y, Links K f y
```

### [cm_probe](ClosureMarkAxis.lean#L50)

Theorem

```lean
theorem cm_probe (c : Coupled K D) (fu : D f u)
    (et : Links K e t) (pt : Partner K e t) (pu : Partner K e u) :
    ∃ b, Aligned (Links K) f b ∧ Links K f b
```

## ClosureMarkMotion

### [cm_axis](ClosureMarkMotion.lean#L39)

Theorem

```lean
theorem cm_axis (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    Origin (Links K) o ∧ RawOrient K e ∧
      ∃ D i, Coupled K D ∧ D e i ∧ Partner K f i ∧
        ∀ a, Partner K e a → ¬ Links K i a
```

### [cm_horizontal](ClosureMarkMotion.lean#L59)

Theorem

```lean
theorem cm_horizontal (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (addr : Address K e j) (quiet : Same (Links K) f o j) :
    Aligned (Links K) e j
```

### [cm_reverse](ClosureMarkMotion.lean#L34)

Theorem

```lean
theorem cm_reverse (c : Coupled K D) : Coupled K (Reverse D)
```

### [cm_twice](ClosureMarkMotion.lean#L74)

Theorem

```lean
theorem cm_twice (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x)
    (c : Coupled K D) (ei : D e i) (ij : D i j)
    (quiet : ∀ a, Partner K e a → ¬ Links K i a) :
    Partner K f i ∧ Partner K e j
```

## ClosureMarkReturn

### [cm_contact](ClosureMarkReturn.lean#L37)

Definition

```lean
def cm_contact (K : X → X → X → Prop) (e : X) :=
  ∃ x D i j, Links K e x ∧ Coupled K D ∧ D e i ∧ D i j ∧ Links K j x ∧
    ∀ a, Partner K e a → ¬ Links K i a
```

### [cm_contact_of](ClosureMarkReturn.lean#L41)

Theorem

```lean
theorem cm_contact_of (r : ReturnsAt K e f o) : cm_contact K e
```

### [cm_exact](ClosureMarkReturn.lean#L74)

Theorem

```lean
theorem cm_exact :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧ cm_contact K e) ↔
      ∃ i, ReturnsAt K e i o
```

### [cm_growth](ClosureMarkReturn.lean#L84)

Theorem

```lean
theorem cm_growth :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧ cm_contact K e ∧
      pp_grows K e o) ↔ ∃ i, pp_input K e i o
```

### [cm_return](ClosureMarkReturn.lean#L69)

Theorem

```lean
theorem cm_return (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (test : cm_contact K e) : ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [cm_select](ClosureMarkReturn.lean#L49)

Theorem

```lean
theorem cm_select (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (ex : Links K e x) (c : Coupled K D) (ei : D e i)
    (ij : D i j) (jx : Links K j x) (quiet : ∀ a, Partner K e a → ¬ Links K i a) :
    j=e ∧ Partner K f i ∧ ReturnsAt K e i o
```

## ClosureMarkGap

### [cm_line_iff](ClosureMarkGap.lean#L45)

Theorem

```lean
theorem cm_line_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) :
    cm_contact K e ↔ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [cm_orbits](ClosureMarkGap.lean#L37)

Theorem

```lean
theorem cm_orbits (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ D i j, Coupled K D ∧ D e i ∧ D i j ∧ Partner K f i ∧ Partner K e j ∧
      ∀ a, Partner K e a → ¬ Links K i a
```

### [cm_strict](ClosureMarkGap.lean#L55)

Theorem

```lean
theorem cm_strict :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ pp_grows K e o ∧
      cm_contact K e ∧ ¬ px_cross K e f ∧ ¬ ReturnsAt K e f o ∧
      ∃ i, i≠f ∧ Partner K f i ∧ pp_input K e i o
```

## ClosureProbe

### [cl_divide](ClosureProbe.lean#L65)

Theorem

```lean
theorem cl_divide (p : Spine Q e f o) (ab : Abelian Q e f)
    (ra : Radial Q e a) (na : ¬ Origin Q a)
    (aa : Times Q e f a a b) (ba : Times Q e f b a d) (uu : Times Q e f u u d) :
    ∃ z, Times Q e f z z a
```

### [cl_full](ClosureProbe.lean#L37)

Definition

```lean
def cl_full (K : X → X → X → Prop) :=
  ∀ D, Dilation (Links K) D →
    (∃ a b c d s t, K a b s ∧ K c d t ∧ ProbeHit (Links K) D s t) →
    ∃ x y u v, K x y u ∧ K y x v ∧ ProbeHit (Links K) D u v
```

### [cl_history](ClosureProbe.lean#L92)

Theorem

```lean
theorem cl_history (r : ReturnsAt K e f o) (full : cl_full K) : script_sign_history K
```

### [cl_read](ClosureProbe.lean#L44)

Theorem

```lean
theorem cl_read (r : ReturnsAt K e f o) (rd : Radial (Links K) e d)
    (dil : Dilation (Links K) D) (old : ProbeHit (Links K) D d e)
    (xy : K x y u) (yx : K y x v) (hit : ProbeHit (Links K) D u v) :
    Times (Links K) e f u u d
```

### [cl_squares](ClosureProbe.lean#L76)

Theorem

```lean
theorem cl_squares (r : ReturnsAt K e f o) (full : cl_full K)
    (a : X) (ra : Radial (Links K) e a) : ∃ z, Times (Links K) e f z z a
```

### [cl_test](ClosureProbe.lean#L55)

Theorem

```lean
theorem cl_test (r : ReturnsAt K e f o) (rd : Radial (Links K) e d)
    (nd : ¬ Origin (Links K) d) :
    ∃ D, Dilation (Links K) D ∧ ProbeHit (Links K) D d e
```

## ClosureAll

### [cl_all](ClosureAll.lean#L51)

Theorem

```lean
theorem cl_all (r : ReturnsAt K e f o) (h : script_sign_history K)
    (l : K a b x) (m : K c d y) :
    ∃ k s t, K k e s ∧ K e k t ∧ SameProbes (Links K) x y s t
```

### [cl_combine](ClosureAll.lean#L36)

Theorem

```lean
theorem cl_combine (r : ReturnsAt K e f o) (l : K a b x) (m : K c d y) :
    ∃ k z, K k e z ∧ SameProbes (Links K) x y z e
```

### [cl_growth](ClosureAll.lean#L67)

Theorem

```lean
theorem cl_growth (r : ReturnsAt K e f o) : cl_full K ↔ pp_grows K e o
```

### [cl_iff](ClosureAll.lean#L61)

Theorem

```lean
theorem cl_iff (r : ReturnsAt K e f o) : cl_full K ↔ script_sign_history K
```

### [cl_symmetric](ClosureAll.lean#L70)

Theorem

```lean
theorem cl_symmetric (r : ReturnsAt K e f o) : cl_full K ↔ pp_symmetric K e
```

## ClosureHeight

### [cl_at](ClosureHeight.lean#L69)

Theorem

```lean
theorem cl_at (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (ab : K a b u) (ba : K b a v) {S : X → Prop} (fs : Batch S) :
    ∃ x, K x y u ∧ K y x v ∧ ∀ t, S t → ¬ SameRow (Links K) x t
```

### [cl_height](ClosureHeight.lean#L35)

Theorem

```lean
theorem cl_height (r : ReturnsAt K e f o) {S : X → Prop} (fs : Batch S) :
    ∃ h, Radial (Links K) e h ∧ ¬ Origin (Links K) h ∧ ¬ S h
```

### [cl_heights](ClosureHeight.lean#L43)

Theorem

```lean
theorem cl_heights (p : Spine Q e f o) {S : X → Prop} (fs : Batch S)
    (br : Bridge Q Q D) :
    Batch (fun t => ∃ x, S x ∧ ∃ y a, D x y ∧ Grid Q e f a t y)
```

### [cl_lift](ClosureHeight.lean#L56)

Theorem

```lean
theorem cl_lift (p : Spine Q e f o)
    (ry : Radial Q e y) (ny : ¬ Origin Q y)
    (ra : Radial Q e a) (rh : Radial Q e h) :
    ∃ z b, Grid Q e f b h z ∧ Projective.pairing Q e z y a
```

## ClosureLoop

### [cl_close](ClosureLoop.lean#L42)

Theorem

```lean
theorem cl_close (r : ReturnsAt K e f o) (full : cl_full K)
    (ny : ¬ Origin (Links K) y) (l : K a b u) (m : K c d v)
    {S : X → Prop} (fs : Batch S) :
    ∃ x s t, K x y s ∧ K y x t ∧ SameProbes (Links K) u v s t ∧
      ∀ w, S w → ¬ SameRow (Links K) x w
```

### [cl_every](ClosureLoop.lean#L51)

Theorem

```lean
theorem cl_every (r : ReturnsAt K e f o) (full : cl_full K)
    (ny : ¬ Origin (Links K) y) : cl_loop K y
```

### [cl_linked](ClosureLoop.lean#L57)

Theorem

```lean
theorem cl_linked (r : ReturnsAt K e f o) (dil : Dilation (Links K) D)
    (old : ProbeHit (Links K) D x y) :
    ∃ M N, LinkedPair K M N ∧ ∀ a b, ProbeHit (Links K) M a b ↔ ProbeHit (Links K) D a b
```

### [cl_loop](ClosureLoop.lean#L37)

Definition

```lean
def cl_loop (K : X → X → X → Prop) (y : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ a b u v, K a y u ∧ K y b v ∧ ProbeHit (Links K) M u v) →
      ∃ x s t, K x y s ∧ K y x t ∧ ProbeHit (Links K) M s t
```

### [cl_loop_iff](ClosureLoop.lean#L75)

Theorem

```lean
theorem cl_loop_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y) :
    cl_loop K y ↔ cl_full K
```

## ClosureAllocate

### [cl_allocate](ClosureAllocate.lean#L70)

Theorem

```lean
theorem cl_allocate {I : A → Prop} {S : X → Prop} (fi : Batch I) (fs : Batch S)
    (split : ∀ a b, I a → I b → a=b ∨ a≠b) (R : A → X → Prop)
    (supply : ∀ a, I a → ∀ T, Batch T → ∃ x, R a x ∧ ∀ t, T t → ¬ SameRow Q x t) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, S x → T x) ∧ ∃ F : A → X → Prop,
      (∀ a, I a → ∃ x, F a x) ∧ (∀ a x y, F a x → F a y → x=y) ∧
      (∀ a x, F a x → I a ∧ T x ∧ R a x ∧ ∀ t, S t → ¬ SameRow Q x t) ∧
      ∀ a b x y, F a x → F b y → SameRow Q x y → a=b
```

### [cl_pairs](ClosureAllocate.lean#L45)

Theorem

```lean
theorem cl_pairs {S : A → Prop} {T : B → Prop} (fs : Batch S) (ft : Batch T) :
    Batch (fun p : A × B => S p.1 ∧ T p.2)
```

### [cl_union](ClosureAllocate.lean#L36)

Theorem

```lean
theorem cl_union {S T : A → Prop} (fs : Batch S) (ft : Batch T) :
    Batch (fun x => S x ∨ T x)
```

## ClosureStore

### [cl_build](ClosureStore.lean#L70)

Theorem

```lean
theorem cl_build (r : ReturnsAt K e f o) (full : cl_full K) (fs : Batch S)
    (hy : Growth.Step K S y) (ny : ¬ Origin (Links K) y) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ cl_store K S T y
```

### [cl_copy](ClosureStore.lean#L47)

Theorem

```lean
theorem cl_copy (r : ReturnsAt K e f o) (same : SameProbes (Links K) x y u v) (z : X) :
    (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)
```

### [cl_emits](ClosureStore.lean#L36)

Definition

```lean
def cl_emits (K : X → X → X → Prop) (S : X → Prop) (z : X) :=
  ∃ a b, S a ∧ S b ∧ K a b z
```

### [cl_finite](ClosureStore.lean#L39)

Theorem

```lean
theorem cl_finite (r : ReturnsAt K e f o) (fs : Batch S) :
    Batch (cl_emits K S)
```

### [cl_store](ClosureStore.lean#L60)

Definition

```lean
def cl_store (K : X → X → X → Prop) (S T : X → Prop) (y : X) :=
  ∃ F : X × X → X → Prop,
    (∀ u v, cl_emits K S u → cl_emits K S v → ∃ x, F (u,v) x) ∧
    (∀ i x z, F i x → F i z → x=z) ∧
    (∀ i j x z, F i x → F j z → SameRow (Links K) x z → i=j) ∧
    ∀ i x, F i x → cl_emits K S i.1 ∧ cl_emits K S i.2 ∧ T x ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) x w) ∧
      ∃ s t, T s ∧ T t ∧ K x y s ∧ K y x t ∧ SameProbes (Links K) i.1 i.2 s t ∧
        ∀ z, (K i.1 i.2 z ↔ K s t z) ∧ (K i.2 i.1 z ↔ K t s z)
```

## ClosureBound

### [cl_bound](ClosureBound.lean#L38)

Definition

```lean
def cl_bound (K : X → X → X → Prop) (S : X → Prop) (y : X) :=
  (∃ m, S m ∧ K m m y) ∧ ∀ z, Growth.Step K S z → Range.Precedes K z y
```

### [cl_extend](ClosureBound.lean#L73)

Theorem

```lean
theorem cl_extend (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) : ∃ T, cl_larger K S T
```

### [cl_finite_iff](ClosureBound.lean#L91)

Theorem

```lean
theorem cl_finite_iff (r : ReturnsAt K e f o) :
    cl_full K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

### [cl_four](ClosureBound.lean#L82)

Theorem

```lean
theorem cl_four (grow : ∀ a b c d : X, ∃ T,
    cl_larger K (fun x => ((x=a ∨ x=b) ∨ x=c) ∨ x=d) T) : cl_full K
```

### [cl_larger](ClosureBound.lean#L69)

Definition

```lean
def cl_larger (K : X → X → X → Prop) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧
    ∃ y, cl_bound K S y ∧ (∀ x, S x → ¬ SameRow (Links K) y x) ∧ cl_store K S T y
```

### [cl_outside](ClosureBound.lean#L48)

Theorem

```lean
theorem cl_outside (r : ReturnsAt K e f o) (a : cl_bound K S y) :
    ∀ x, S x → ¬ SameRow (Links K) y x
```

### [cl_top](ClosureBound.lean#L61)

Theorem

```lean
theorem cl_top (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) : ∃ y, cl_bound K S y
```

### [cl_unique](ClosureBound.lean#L41)

Theorem

```lean
theorem cl_unique (r : ReturnsAt K e f o) (a : cl_bound K S y) (b : cl_bound K S z) :
    y=z
```

### [cl_visible](ClosureBound.lean#L56)

Theorem

```lean
theorem cl_visible (r : ReturnsAt K e f o) (sm : S m) (mm : K m m y) :
    cl_bound K S y ↔ ∀ x, S x → History.Visible K e f y x
```

## ClosureTwo

### [cl_ratio](ClosureTwo.lean#L36)

Theorem

```lean
theorem cl_ratio (r : ReturnsAt K e f o) (xy : K x y d) (bb : K b b z) :
    ∃ j a, K j e a ∧ SameProbes (Links K) a z d e
```

### [cl_reduce](ClosureTwo.lean#L59)

Theorem

```lean
theorem cl_reduce (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (l : K a b u) (m : K c d v) :
    ∃ x s t, K x h s ∧ K h h t ∧ SameProbes (Links K) u v s t
```

### [cl_two](ClosureTwo.lean#L71)

Theorem

```lean
theorem cl_two (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (test : ∀ x, ∃ T y, cl_store K (fun z => z=h ∨ z=x) T y) : cl_full K
```

### [cl_two_iff](ClosureTwo.lean#L80)

Theorem

```lean
theorem cl_two_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    (∀ x, ∃ T, cl_larger K (fun z => z=h ∨ z=x) T) ↔
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

## ClosureSharp

### [cl_gap](ClosureSharp.lean#L93)

Theorem

```lean
theorem cl_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Expands K K ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧ ¬ cl_full K ∧
      ∀ h, ¬ Origin (Links K) h →
        ¬ cl_star K h ∧ ¬ ∀ x, ∃ T, cl_larger K (fun z => z=h ∨ z=x) T
```

### [cl_single](ClosureSharp.lean#L54)

Theorem

```lean
theorem cl_single (r : ReturnsAt K e f o) (a : X) :
    ∃ T, cl_larger K (fun z => z=a) T
```

### [cl_star](ClosureSharp.lean#L36)

Definition

```lean
def cl_star (K : X → X → X → Prop) (h : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ x u v, K x h u ∧ K h h v ∧ ProbeHit (Links K) M u v) →
      ∃ z s t, K z h s ∧ K h z t ∧ ProbeHit (Links K) M s t
```

### [cl_star_iff](ClosureSharp.lean#L41)

Theorem

```lean
theorem cl_star_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_star K h ↔ cl_full K
```

## ClosureThermal

### [cl_center](ClosureThermal.lean#L45)

Theorem

```lean
theorem cl_center (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ CentreRoots K
```

### [cl_cycle](ClosureThermal.lean#L60)

Theorem

```lean
theorem cl_cycle (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ ordered_cycle K
```

### [cl_cycle_ceiling](ClosureThermal.lean#L75)

Theorem

```lean
theorem cl_cycle_ceiling (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_full K ↔ cl_identity K h ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

### [cl_identity](ClosureThermal.lean#L35)

Definition

```lean
def cl_identity (K : X → X → X → Prop) (h : X) :=
  (∃ x u v, K x h u ∧ K h h v ∧ Links K u v) →
    ∃ z s t, K z h s ∧ K h z t ∧ Links K s t
```

### [cl_products](ClosureThermal.lean#L56)

Theorem

```lean
theorem cl_products (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ ∃ d, ordered_products r.spine d
```

### [cl_request](ClosureThermal.lean#L39)

Theorem

```lean
theorem cl_request (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x u v, K x h u ∧ K h h v ∧ Links K u v
```

### [cl_thermal](ClosureThermal.lean#L67)

Theorem

```lean
theorem cl_thermal (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_star K h ↔ cl_identity K h ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w
```

## ClosureLimits

### [cl_real](ClosureLimits.lean#L37)

Theorem

```lean
theorem cl_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Expands K K ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (∀ h, ¬ Origin (Links K) h → ¬ cl_identity K h) ∧ ¬ cl_full K
```

### [cl_skew](ClosureLimits.lean#L53)

Theorem

```lean
theorem cl_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ joint_bound K e f o ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ h, ¬ Origin (Links K) h → cl_identity K h) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧ ¬ cl_full K
```

## ClosureTime

### [cl_evolution](ClosureTime.lean#L63)

Theorem

```lean
theorem cl_evolution (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) (n : Nat) :
    let A := cl_stage K S n
    ∃ y, cl_bound K A y ∧ (∀ u, cl_bound K A u → u=y) ∧
      (∀ x, A x → ¬ SameRow (Links K) y x) ∧
      (∀ x, A x → History.Visible K e f y x) ∧
      (∀ z, cl_bound K (cl_stage K S (n+1)) z ↔ K y y z) ∧
      ∃ T, cl_larger K A T ∧ cl_store K A T y
```

### [cl_history_at](ClosureTime.lean#L80)

Theorem

```lean
theorem cl_history_at (r : ReturnsAt K e f o) (full : cl_full K)
    (n : Nat) (fs : Batch S) (live : ∃ x, S x) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → cl_larger K (A k) (A (k+1))
```

### [cl_includes](ClosureTime.lean#L95)

Theorem

```lean
theorem cl_includes {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → cl_larger K (A k) (A (k+1))) {i j : Nat} (le : i≤j)
    (end' : j≤n) (sx : A i x) : A j x
```

### [cl_next](ClosureTime.lean#L37)

Theorem

```lean
theorem cl_next (r : ReturnsAt K e f o) (top : cl_bound K S y) :
    cl_bound K (Growth.Step K S) z ↔ K y y z
```

### [cl_persist](ClosureTime.lean#L104)

Theorem

```lean
theorem cl_persist (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → cl_larger K (A k) (A (k+1))) {i j : Nat} (lt : i<j)
    (end' : j≤n) :
    (∀ x, A i x → A j x) ∧
    (∀ L, FullReply K L → ∀ x y z, A i x → A i y → A i z →
      (Growth.Seen L (A j) x y z ↔ Growth.Seen K (A i) x y z)) ∧
    ∃ y, A j y ∧ cl_bound K (A i) y ∧ (∀ x, A i x → ¬ SameRow (Links K) y x) ∧
      cl_store K (A i) (A (i+1)) y
```

### [cl_stage](ClosureTime.lean#L49)

Definition

```lean
def cl_stage (K : X → X → X → Prop) (S : X → Prop) (n : Nat) : X → Prop :=
  Nat.rec S (fun _ B => Growth.Step K B) n
```

### [cl_stages](ClosureTime.lean#L52)

Theorem

```lean
theorem cl_stages (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) (n : Nat) :
    Batch (cl_stage K S n) ∧ ∃ x, cl_stage K S n x
```

## ClosureDatum

### [cl_datum](ClosureDatum.lean#L37)

Definition

```lean
def cl_datum (K : X → X → X → Prop) :=
  WholeComparison K ∧ ∃ h x, Links K h x ∧ cl_star K h
```

### [cl_exact](ClosureDatum.lean#L40)

Theorem

```lean
theorem cl_exact : cl_datum K ↔ WholeComparison K ∧ cl_full K
```

### [cl_local](ClosureDatum.lean#L63)

Theorem

```lean
theorem cl_local : cl_datum K ↔
    ∃ e o, (∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      cm_contact K e ∧ cl_star K e
```

### [cl_return](ClosureDatum.lean#L50)

Theorem

```lean
theorem cl_return (r : ReturnsAt K e f o) : cl_datum K ↔ pp_input K e f o
```

### [cl_select](ClosureDatum.lean#L54)

Theorem

```lean
theorem cl_select (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (test : cm_contact K e) (star : cl_star K e) :
    ∃ i, Partner K f i ∧ pp_input K e i o ∧ cl_datum K
```

### [cl_small](ClosureDatum.lean#L94)

Theorem

```lean
theorem cl_small : cl_datum K ↔ WholeComparison K ∧
    ∃ h x, Links K h x ∧ ∀ a, ∃ T, cl_larger K (fun z => z=h ∨ z=a) T
```

### [cl_state](ClosureDatum.lean#L83)

Theorem

```lean
theorem cl_state : cl_datum K ↔ WholeComparison K ∧
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

### [cl_unmarked](ClosureDatum.lean#L75)

Theorem

```lean
theorem cl_unmarked : cl_datum K ↔ ∃ e f o, pp_input K e f o
```

## ClosureEntry

### [cl_dual](ClosureEntry.lean#L43)

Theorem

```lean
theorem cl_dual (d : cl_datum K) (law : ReturnsAt K e f o) :
    let p := law.spine
      let P := joint_positive p
      let N := joint_negative p
      let base := (E,Z p,Z p)
      let zero := (Z p,Z p,Z p)
      (¬ ∀ x y, Adjoint (Links K) e f x y → x=y) ∧
      ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        (∀ j, ordered_phase p j ↔ eqc j i ∨ eqc j (neg p i)) ∧
        ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        let b := B (B base)
        let c := C (C base)
        ¬ ordered_eq3 b zero ∧ ¬ ordered_eq3 c zero ∧ ¬ ordered_eq3 b c ∧
        eqc b.1 (ordered_h p v v) ∧ eqc c.1 (neg p (ordered_h p v v)) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x y, eqc (N (B x) y) (neg p (N x (B y))) ∧
          eqc (N (B (B x)) y) (N x (B (B y))) ∧
          eqc (P (C x) y) (neg p (P x (C y))) ∧
          eqc (P (C (C x)) y) (P x (C (C y)))
```

### [cl_exists](ClosureEntry.lean#L104)

Theorem

```lean
theorem cl_exists :
    ∃ (X : Type) (K : X → X → X → Prop), cl_datum K ∧
      (∀ n, fold_record K n (cl_datum K)) ∧
      ∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → cl_larger K (A k) (A (k+1))
```

### [cl_geometry](ClosureEntry.lean#L71)

Theorem

```lean
theorem cl_geometry (d : cl_datum K) :
    ∃ e f o, let Q := Links K
      let L := Dual Q e false
      ReturnsAt K e f o ∧ Start Q e f o ∧ pr_basis Q e f o ∧
      Partners K L e f o ∧ sd_reproduce K L ∧ contact_least Q K e f o ∧
      Expands K K ∧ joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

### [cl_record](ClosureEntry.lean#L84)

Theorem

```lean
theorem cl_record (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔
      R (WholeComparison K) ∧ R (∃ h x, Links K h x ∧ cl_star K h) ∧
      R (cl_full K) ∧ R (∃ e f o, pp_input K e f o) ∧
      R (cl_datum K ↔ WholeComparison K ∧ cl_full K) ∧
      R (cl_datum K ↔ WholeComparison K ∧
        ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
      R (cl_datum K ↔ WholeComparison K ∧
        ∃ h x, Links K h x ∧ ∀ a, ∃ T, cl_larger K (fun z => z=h ∨ z=a) T) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```
