# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [state-audit.json](state-audit.json).

## StateExchangeBase

### [se_prepare](StateExchangeBase.lean#L48)

Theorem

```lean
theorem se_prepare (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D
```

### [se_setup](StateExchangeBase.lean#L39)

Definition

```lean
def se_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ RawOrient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)
```

### [se_vertical](StateExchangeBase.lean#L86)

Theorem

```lean
theorem se_vertical (h : se_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b
```

## StateExchangeSlide

### [se_begin](StateExchangeSlide.lean#L45)

Theorem

```lean
theorem se_begin (h : se_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z
```

### [se_live](StateExchangeSlide.lean#L41)

Theorem

```lean
theorem se_live (h : se_setup K e i o D) : ¬ Origin L i
```

### [se_pin](StateExchangeSlide.lean#L37)

Theorem

```lean
theorem se_pin (h : se_setup K e i o D) (hz : Origin L z) : z=o
```

### [se_slide](StateExchangeSlide.lean#L58)

Theorem

```lean
theorem se_slide (h : se_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y
```

### [se_total](StateExchangeSlide.lean#L79)

Theorem

```lean
theorem se_total (h : se_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u
```

### [se_turn](StateExchangeSlide.lean#L76)

Definition

```lean
def se_turn (Q D : X → X → Prop) (i x u : X) :=
  (∃ w, D x w ∧ Same Q i w u) ∧ (∃ w, D u w ∧ Same Q i w x)
```

## StateExchangeProbes

### [se_commute](StateExchangeProbes.lean#L37)

Theorem

```lean
theorem se_commute (c : Coupled K D) (m : LinkedPair K M N)
    (xy : M x y) (xu : D x u) (yv : D y v) (uw : M u w) : SameRow L v w
```

### [se_follow](StateExchangeProbes.lean#L76)

Theorem

```lean
theorem se_follow (c : Coupled K D) (m : LinkedPair K M N) (ni : ¬ Origin L i)
    (tx : se_turn L D i x u) (xa : M x a) (ub : M u b) : se_turn L D i a b
```

### [se_pair](StateExchangeProbes.lean#L47)

Theorem

```lean
theorem se_pair (h : se_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y
```

### [se_probes](StateExchangeProbes.lean#L64)

Theorem

```lean
theorem se_probes (h : se_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u
```

## StateExchangeRail

### [se_incline](StateExchangeRail.lean#L39)

Theorem

```lean
theorem se_incline (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w
```

### [se_level](StateExchangeRail.lean#L60)

Theorem

```lean
theorem se_level (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b
```

### [se_read](StateExchangeRail.lean#L86)

Theorem

```lean
theorem se_read (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x
```

## StateExchangeRelay

### [se_push](StateExchangeRelay.lean#L60)

Theorem

```lean
theorem se_push (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u
```

### [se_relay](StateExchangeRelay.lean#L47)

Theorem

```lean
theorem se_relay (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a
```

### [se_track](StateExchangeRelay.lean#L37)

Theorem

```lean
theorem se_track (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v
```

## StateExchangeEdge

### [se_case](StateExchangeEdge.lean#L37)

Theorem

```lean
theorem se_case (h : se_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a
```

### [se_coupled](StateExchangeEdge.lean#L79)

Theorem

```lean
theorem se_coupled (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i)
```

### [se_edge](StateExchangeEdge.lean#L46)

Theorem

```lean
theorem se_edge (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v
```

## StateExchangeReturn

### [se_contact](StateExchangeReturn.lean#L53)

Theorem

```lean
theorem se_contact (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    cm_contact K e
```

### [se_exact](StateExchangeReturn.lean#L70)

Theorem

```lean
theorem se_exact :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x)) ↔ ∃ i, ReturnsAt K e i o
```

### [se_growth](StateExchangeReturn.lean#L82)

Theorem

```lean
theorem se_growth :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x) ∧ pp_grows K e o) ↔
      ∃ i, pp_input K e i o
```

### [se_return](StateExchangeReturn.lean#L65)

Theorem

```lean
theorem se_return (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [se_swap](StateExchangeReturn.lean#L40)

Theorem

```lean
theorem se_swap (h : se_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a
```

## StateExchangeColumn

### [se_active](StateExchangeColumn.lean#L40)

Theorem

```lean
theorem se_active (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) : ¬ Origin L e
```

### [se_close](StateExchangeColumn.lean#L66)

Theorem

```lean
theorem se_close (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b)
    (addr : ∀ u, Address K e u) (sl : Slide L f M) (oe : M o e)
    (xo : M x o) (cell : K x e z) : ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [se_column](StateExchangeColumn.lean#L86)

Theorem

```lean
theorem se_column :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z)) ↔ ∃ i, ReturnsAt K e i o
```

### [se_weak](StateExchangeColumn.lean#L59)

Theorem

```lean
theorem se_weak (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

## StateExchangeEntry

### [se_axis](StateExchangeEntry.lean#L39)

Theorem

```lean
theorem se_axis (g : OrbitEquation K e f o) (rep : lg_repeat K e o) :
    pp_axis K e o
```

### [se_datum](StateExchangeEntry.lean#L83)

Theorem

```lean
theorem se_datum :
    cl_datum K ↔ (∃ a b : X, a≠b) ∧ ∃ e o, (∃ f, OrbitEquation K e f o) ∧
      lg_repeat K e o ∧ lg_near K e ∧ (∃ x, Links K e x)
```

### [se_full](StateExchangeEntry.lean#L71)

Theorem

```lean
theorem se_full :
    ((∃ f, OrbitEquation K e f o) ∧ lg_repeat K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z)) ↔ ∃ i, pp_input K e i o
```

### [se_possible](StateExchangeEntry.lean#L125)

Theorem

```lean
theorem se_possible (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) : ¬¬ cl_datum K
```

### [se_proper](StateExchangeEntry.lean#L108)

Theorem

```lean
theorem se_proper :
    cl_datum K ↔ ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      ∃ x, Links K e x ∧ e≠x
```

### [se_repeat](StateExchangeEntry.lean#L59)

Theorem

```lean
theorem se_repeat :
    ((∃ f, OrbitEquation K e f o) ∧ lg_repeat K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x)) ↔ ∃ i, pp_input K e i o
```

### [se_singleton](StateExchangeEntry.lean#L97)

Theorem

```lean
theorem se_singleton :
    let K := fun (_ _ _ : Unit) => True
    OrbitEquation K () () () ∧ lg_repeat K () () ∧ lg_near K () ∧
      (∀ x, ∃ z, K x () z) ∧ (∃ x, Links K () x) ∧ ¬ cl_datum K
```

## StateProbe

### [st_line](StateProbe.lean#L55)

Theorem

```lean
theorem st_line (p : Spine Q e f o) (g : Grid Q e f y b x) :
    SameProbes Q y y x y
```

### [st_plane](StateProbe.lean#L66)

Theorem

```lean
theorem st_plane (p : Spine Q e f o) (ry : Radial Q e y) :
    ∃ v, ¬ Origin Q v ∧ SameProbes Q y y v y ∧
      ∀ t, ∃ w, SameProbes Q y y w y ∧ SameProbes Q w v t v
```

### [st_pull](StateProbe.lean#L47)

Theorem

```lean
theorem st_pull (r : ReturnsAt K e f o) (cpl : Coupled K D)
    (ax : D a x) (by' : D b y) (cu : D c u) (dv : D d v)
    (s : SameProbes (Links K) x y u v) : SameProbes (Links K) a b c d
```

### [st_sweep](StateProbe.lean#L86)

Theorem

```lean
theorem st_sweep (r : ReturnsAt K e f o) (y : X) :
    ∃ v, ¬ Origin (Links K) v ∧ SameProbes (Links K) y y v y ∧
      ∀ t, ∃ w, SameProbes (Links K) y y w y ∧ SameProbes (Links K) w v t v
```

### [st_transport](StateProbe.lean#L36)

Theorem

```lean
theorem st_transport (r : ReturnsAt K e f o) (cpl : Coupled K D)
    (ax : D a x) (by' : D b y) : SameProbes (Links K) a b x y
```

## StateFixed

### [st_fixed](StateFixed.lean#L64)

Theorem

```lean
theorem st_fixed (whole : WholeComparison K) :
    (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)
```

### [st_new](StateFixed.lean#L45)

Theorem

```lean
theorem st_new (r : ReturnsAt K e f o) (sa : S a) (sy : S y) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) a y x y) : st_step K S x
```

### [st_old](StateFixed.lean#L43)

Theorem

```lean
theorem st_old (sx : S x) : st_step K S x := .inl (.inl sx)

theorem st_new (r : ReturnsAt K e f o) (sa : S a) (sy : S y) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) a y x y) : st_step K S x
```

### [st_step](StateFixed.lean#L37)

Definition

```lean
def st_step (K : X → X → X → Prop) (S : X → Prop) (x : X) :=
  Growth.Step K S x ∨ ∃ a y, S a ∧ S y ∧ ¬ Origin (Links K) y ∧
    SameProbes (Links K) a y x y ∧ ∀ z, (K a y z ↔ K x y z) ∧ (K y a z ↔ K y x z)
```

### [st_three](StateFixed.lean#L55)

Theorem

```lean
theorem st_three (whole : WholeComparison K) (live : ∃ x, S x) (x : X) :
    st_step K (st_step K (st_step K S)) x
```

### [st_two](StateFixed.lean#L49)

Theorem

```lean
theorem st_two (r : ReturnsAt K e f o) (sy : S y) (ny : ¬ Origin (Links K) y) (x : X) :
    st_step K (st_step K S) x
```

### [st_unique](StateFixed.lean#L83)

Theorem

```lean
theorem st_unique (whole : WholeComparison K) :
    (∃ S : X → Prop, (∃ a, S a) ∧ (∀ x, st_step K S x ↔ S x) ∧
      ∀ T : X → Prop, (∃ a, T a) → (∀ x, st_step K T x ↔ T x) → ∀ x, S x ↔ T x) ∧
    (∀ x, st_step K (fun _ => False) x ↔ False) ∧
    ∃ S : X → Prop, (∃ a, S a) ∧ (∀ x, Growth.Step K S x ↔ S x) ∧
      ∃ x, st_step K (st_step K S) x ∧ ¬ S x
```

## StateSharp

### [st_missed](StateSharp.lean#L48)

Theorem

```lean
theorem st_missed (r : ReturnsAt K e f o) :
    ∃ t, Links K t e ∧ ¬ Radial (Links K) e t ∧ ¬ st_step K (fun z => z=o ∨ z=e) t
```

### [st_sharp](StateSharp.lean#L77)

Theorem

```lean
theorem st_sharp (r : ReturnsAt K e f o) :
    ∃ x, ¬ st_step K (st_step K (fun t => t=o)) x ∧
      st_step K (st_step K (st_step K (fun t => t=o))) x
```

### [st_start](StateSharp.lean#L35)

Theorem

```lean
theorem st_start (r : ReturnsAt K e f o) (x : X) :
    st_step K (fun t => t=o) x ↔ x=o ∨ x=e
```

## StateOffset

### [st_every](StateOffset.lean#L66)

Theorem

```lean
theorem st_every (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    ¬ Origin (Links K) v ∧ ∀ t, ∃ w, SameProbes (Links K) y y w y ∧
      SameProbes (Links K) w v t v
```

### [st_offset](StateOffset.lean#L36)

Theorem

```lean
theorem st_offset (p : Spine Q e f o) (ry : Radial Q e y) (ny : ¬ Origin Q y)
    (same : SameProbes Q y y v y) (fresh : ¬ SameRow Q v y) :
    ∃ b, Grid Q e f y b v ∧ ¬ Origin Q b
```

### [st_reach](StateOffset.lean#L53)

Theorem

```lean
theorem st_reach (p : Spine Q e f o) (g : Grid Q e f y b v) (nb : ¬ Origin Q b)
    (t : X) : ∃ w, SameProbes Q y y w y ∧ SameProbes Q w v t v
```

## StateRead

### [st_at](StateRead.lean#L36)

Theorem

```lean
theorem st_at (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (a b : X) {S : X → Prop} (fs : Batch S) :
    ∃ x, SameProbes (Links K) a b x y ∧ ∀ t, S t → ¬ SameRow (Links K) x t
```

### [st_first](StateRead.lean#L61)

Theorem

```lean
theorem st_first (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    {S : X → Prop} (sy : S y) (fs : Batch S) :
    ∃ v, st_step K S v ∧ SameProbes (Links K) y y v y ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) v w)
```

### [st_read](StateRead.lean#L70)

Theorem

```lean
theorem st_read (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    (a b : X) :
    ∃ w, SameProbes (Links K) y y w y ∧ SameProbes (Links K) a b w v ∧
      ∀ z, (K a b z ↔ K w v z) ∧ (K b a z ↔ K v w z)
```

## StateTurn

### [st_local](StateTurn.lean#L87)

Theorem

```lean
theorem st_local : cl_datum K ↔ WholeComparison K ∧
    ∃ y v, ¬ Origin (Links K) y ∧ SameProbes (Links K) y y v y ∧
      ¬ SameRow (Links K) v y ∧ st_test K y v
```

### [st_products](StateTurn.lean#L73)

Theorem

```lean
theorem st_products (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_turn K y v ↔ ∃ d, ordered_products r.spine d
```

### [st_test](StateTurn.lean#L37)

Definition

```lean
def st_test (K : X → X → X → Prop) (y v : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ a s t, SameProbes (Links K) y y a y ∧ K a v s ∧ K v v t ∧ ProbeHit (Links K) M s t) →
    ∃ w u z, SameProbes (Links K) y y w y ∧ K w v u ∧ K v w z ∧ ProbeHit (Links K) M u z
```

### [st_test_iff](StateTurn.lean#L47)

Theorem

```lean
theorem st_test_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_test K y v ↔ cl_full K
```

### [st_thermal](StateTurn.lean#L78)

Theorem

```lean
theorem st_thermal (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_test K y v ↔ st_turn K y v ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w
```

### [st_turn](StateTurn.lean#L44)

Definition

```lean
def st_turn (K : X → X → X → Prop) (y v : X) :=
  ∃ w u z, SameProbes (Links K) y y w y ∧ K w v u ∧ K v w z ∧ Links K u z
```

### [st_turn_iff](StateTurn.lean#L62)

Theorem

```lean
theorem st_turn_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_turn K y v ↔ cl_identity K v
```

## StateInput

### [st_exact](StateInput.lean#L70)

Theorem

```lean
theorem st_exact : st_input K ↔ cl_datum K
```

### [st_input](StateInput.lean#L60)

Definition

```lean
def st_input (K : X → X → X → Prop) :=
  ∃ e f o v x, OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧
    SameProbes (Links K) e e v e ∧ Links K e x ∧ ¬ Links K v x ∧ st_test K e v
```

### [st_lean](StateInput.lean#L83)

Theorem

```lean
theorem st_lean : st_input K ↔
    ∃ e f o x y, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      Links K e x ∧ ¬ Links K e y
```

### [st_return](StateInput.lean#L65)

Theorem

```lean
theorem st_return (g : OrbitEquation K e f o) (ax : pp_axis K e o) (near : lg_near K e)
    (ex : Links K e x) (vx : ¬ Links K v x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o
```

### [st_witness](StateInput.lean#L38)

Theorem

```lean
theorem st_witness (r : ReturnsAt K e f o) :
    ∃ v x, SameProbes (Links K) e e v e ∧ Links K e x ∧ ¬ Links K v x
```

## StateSign

### [st_exclusive](StateSign.lean#L42)

Theorem

```lean
theorem st_exclusive (p : Spine (Links K) e f o) {a b : Rc} (live : ¬ eqc a (Z p)) :
    eqc a b → ¬ eqc a (neg p b)
```

### [st_sign](StateSign.lean#L50)

Theorem

```lean
theorem st_sign (r : ReturnsAt K e f o) (c : Bool) (v : V)
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let D := joint_generator p c v
    let b := (E,Z p,Z p)
    let x := D b
    (∀ u w, joint_read p c u (D u) w (D w)) ∧
    (eqc (P (D x) b) (P x x) ↔ c=false) ∧
    (eqc (P (D x) b) (neg p (P x x)) ↔ c=true) ∧
    (eqc (N (D x) b) (N x x) ↔ c=true) ∧
    (eqc (N (D x) b) (neg p (N x x)) ↔ c=false)
```

## StatePhase

### [st_both](StatePhase.lean#L61)

Theorem

```lean
theorem st_both (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    let p := r.spine
    st_turn K y v ↔
    ∃ w z s t, ∃ I : Rc, SameProbes (Links K) y y w y ∧ SameProbes (Links K) y y z y ∧
      K w v s ∧ K v w t ∧ K z v t ∧ K v z s ∧ Links K s t ∧
      I.val s ∧ (neg p I).val t ∧ s≠t ∧ ¬ SameRow (Links K) w z ∧
      (∀ J, ordered_phase p J ↔ J.val s ∨ J.val t) ∧
      ordered_products p (ordered_scale p I) ∧ ordered_products p (ordered_scale p (neg p I))
```

### [st_phase](StatePhase.lean#L43)

Theorem

```lean
theorem st_phase (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) (I : Rc) :
    ordered_phase r.spine I ↔
    ∃ w s t, SameProbes (Links K) y y w y ∧ K w v s ∧ K v w t ∧ Links K s t ∧ I.val s
```

## StateOperators

### [st_operators](StateOperators.lean#L44)

Theorem

```lean
theorem st_operators (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    st_turn K y v ↔ ∃ I : Rc, ordered_phase p I ∧
      (∃ w s t, SameProbes (Links K) y y w y ∧ K w v s ∧ K v w t ∧ I.val s ∧ (neg p I).val t) ∧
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

## StateCoordinates

### [st_coordinates](StateCoordinates.lean#L79)

Theorem

```lean
theorem st_coordinates (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    (∀ a b c d, ∃ x, SameProbes (Links K) a b x y ∧ SameProbes (Links K) c d x v) ∧
    (∀ x z, SameProbes (Links K) x y z y → SameProbes (Links K) x v z v →
      SameRow (Links K) x z)
```

### [st_pin](StateCoordinates.lean#L51)

Theorem

```lean
theorem st_pin (p : Spine Q e f o) (g : Grid Q e f y b v)
    (ny : ¬ Origin Q y) (nb : ¬ Origin Q b)
    (sy : SameProbes Q x y z y) (sv : SameProbes Q x v z v) : SameRow Q x z
```

### [st_solve](StateCoordinates.lean#L36)

Theorem

```lean
theorem st_solve (p : Spine Q e f o) (g : Grid Q e f y b v)
    (ny : ¬ Origin Q y) (nb : ¬ Origin Q b)
    (ra : Radial Q e a) (rd : Radial Q e d) :
    ∃ x, Projective.pairing Q e x y a ∧ Projective.pairing Q e x v d
```

## StateRank

### [st_frozen](StateRank.lean#L78)

Theorem

```lean
theorem st_frozen (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    {S : X → Prop} (sy : S y) (mem : S v) :
    ¬ ∃ x z, S x ∧ (∀ a, S a → SameProbes (Links K) x a z a) ∧
       ∀ t, S t → ¬ SameRow (Links K) z t
```

### [st_one](StateRank.lean#L36)

Theorem

```lean
theorem st_one (r : ReturnsAt K e f o) (y : X) :
    ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y ∧
      ∀ z, (K y y z ↔ K x y z) ∧ (K y y z ↔ K y x z)
```

### [st_rank](StateRank.lean#L49)

Theorem

```lean
theorem st_rank (whole : WholeComparison K) :
    (∀ y, ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y) ∧
    ∃ y v, SameProbes (Links K) y y v y ∧ ¬ SameRow (Links K) v y ∧
      (∀ a b c d, ∃ x, SameProbes (Links K) a b x y ∧ SameProbes (Links K) c d x v) ∧
      ∀ x z, SameRow (Links K) x z ↔
        SameProbes (Links K) x y z y ∧ SameProbes (Links K) x v z v
```

### [st_whole_row](StateRank.lean#L66)

Theorem

```lean
theorem st_whole_row (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    (hy : SameProbes (Links K) x y z y) (hv : SameProbes (Links K) x v z v) :
    ∀ L, FullReply K L → ∀ a b, (K x a b ↔ L z a b) ∧ (K a x b ↔ L a z b)
```

## StateDirectStore

### [se_build](StateDirectStore.lean#L53)

Theorem

```lean
theorem se_build (r : ReturnsAt K e f o) (fs : Batch S)
    (hy : Growth.Step K S y) (ny : ¬ Origin (Links K) y) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ se_store K S T y
```

### [se_store](StateDirectStore.lean#L41)

Definition

```lean
def se_store (K : X → X → X → Prop) (S T : X → Prop) (y : X) :=
  ∃ F : X × X → X → Prop,
    (∀ u v, cl_emits K S u → cl_emits K S v → ∃ x, F (u,v) x) ∧
    (∀ i x z, F i x → F i z → x=z) ∧
    (∀ i j x z, F i x → F j z → SameRow (Links K) x z → i=j) ∧
    (∀ i x, F i x → cl_emits K S i.1 ∧ cl_emits K S i.2 ∧ T x ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) x w) ∧
      SameProbes (Links K) i.1 i.2 x y ∧
      (∀ z, (K i.1 i.2 z ↔ K x y z) ∧ (K i.2 i.1 z ↔ K y x z)) ∧
      ∃ s t, Growth.Seen K T x y s ∧ Growth.Seen K T y x t) ∧
    ∀ z, T z ↔ Growth.Step K (fun w => Growth.Step K S w ∨ ∃ i, F i w) z
```

## StateDirectHistory

### [se_anchor](StateDirectHistory.lean#L39)

Definition

```lean
def se_anchor (K : X → X → X → Prop) (S : X → Prop) (y : X) :=
  (∃ m, S m ∧ K m m y) ∧ (¬ Origin (Links K) y) ∧
    (∀ t, S t → ¬ SameRow (Links K) y t) ∧
    ∃ z, K y y z ∧ ∀ t, S t → ¬ K t t z
```

### [se_extend](StateDirectHistory.lean#L56)

Theorem

```lean
theorem se_extend (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ T, se_larger K S T
```

### [se_fresh](StateDirectHistory.lean#L44)

Theorem

```lean
theorem se_fresh (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ y, se_anchor K S y
```

### [se_history](StateDirectHistory.lean#L65)

Theorem

```lean
theorem se_history (r : ReturnsAt K e f o) (n : Nat) (fs : Batch S) (live : ∃ x, S x) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))
```

### [se_includes](StateDirectHistory.lean#L79)

Theorem

```lean
theorem se_includes {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i j : Nat} (le : i≤j)
    (end' : j≤n) (sx : A i x) : A j x
```

### [se_larger](StateDirectHistory.lean#L52)

Definition

```lean
def se_larger (K : X → X → X → Prop) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧
    ∃ y, se_anchor K S y ∧ se_store K S T y
```

### [se_persist](StateDirectHistory.lean#L86)

Theorem

```lean
theorem se_persist (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i j : Nat} (lt : i<j)
    (end' : j≤n) :
    (∀ x, A i x → A j x) ∧
    (∀ L, FullReply K L → ∀ x y z, A i x → A i y → A i z →
      (Growth.Seen L (A j) x y z ↔ Growth.Seen K (A i) x y z)) ∧
    ∃ y, A j y ∧ se_anchor K (A i) y ∧ se_store K (A i) (A (i+1)) y
```

## StateDirectRoute

### [se_collect](StateDirectRoute.lean#L44)

Theorem

```lean
theorem se_collect (P : X → Prop) (R : X → X → Prop)
    (get : ∀ x, ∃ w, P w ∧ R w x) (ft : Batch T) :
    ∃ W : X → Prop, Batch W ∧ (∀ w, W w → P w) ∧ ∀ x, T x → ∃ w, W w ∧ R w x
```

### [se_round](StateDirectRoute.lean#L39)

Definition

```lean
def se_round (K : X → X → X → Prop) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ ∀ x, T x → st_step K S x
```

### [se_route](StateDirectRoute.lean#L67)

Theorem

```lean
theorem se_route (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) (ft : Batch T) :
    ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ (∀ t, T t → C t) ∧
    ∃ y v, se_anchor K S y ∧ A y ∧ B v ∧ ¬ Origin (Links K) v ∧
      (∀ t, A t → ¬ SameRow (Links K) v t) ∧ SameProbes (Links K) y y v y ∧
      ∀ t, T t → ∃ w, B w ∧ SameProbes (Links K) y y w y ∧ SameProbes (Links K) w v t v
```

## StateDirectEntry

### [se_direct_gap](StateDirectEntry.lean#L86)

Theorem

```lean
theorem se_direct_gap :
    ∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ h, ¬ Origin (Links K) h → ¬ cl_identity K h) ∧ ¬ cl_datum K
```

### [se_readback](StateDirectEntry.lean#L98)

Theorem

```lean
theorem se_readback (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i : Nat} (lt : i<n) :
    ∃ y, se_anchor K (A i) y ∧ ∀ a b, cl_emits K (A i) a → cl_emits K (A i) b →
      ∃ x, (∀ w, Growth.Step K (A i) w → ¬ SameRow (Links K) x w) ∧
        SameProbes (Links K) a b x y ∧
        ∀ j, i<j → j≤n → ∀ L, FullReply K L → ∀ z,
          (K a b z ↔ Growth.Seen L (A j) x y z) ∧
          (K b a z ↔ Growth.Seen L (A j) y x z)
```

### [se_realize](StateDirectEntry.lean#L76)

Theorem

```lean
theorem se_realize (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ T A B C, se_larger K S T ∧ se_round K S A ∧ se_round K A B ∧
      se_round K B C ∧ ∀ t, T t → C t
```

### [se_round_strict](StateDirectEntry.lean#L39)

Theorem

```lean
theorem se_round_strict (r : ReturnsAt K e f o) (fs : Batch S)
    (live : ∃ x, S x) (step : se_round K S T) :
    (∀ x, S x → T x) ∧ (∃ y, T y ∧ se_anchor K S y) ∧
      ∀ L, FullReply K L → ∀ x y z, S x → S y → S z →
        (Growth.Seen L T x y z ↔ Growth.Seen K S x y z)
```

### [se_three](StateDirectEntry.lean#L55)

Theorem

```lean
theorem se_three (r : ReturnsAt K e f o) :
    (∀ S T : X → Prop, Batch S → (∃ x, S x) → Batch T →
      ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ ∀ t, T t → C t) ∧
    ∃ t, ∀ A B, se_round K (fun x => x=o) A → se_round K A B → ¬ B t
```

## StateEntry

### [st_exists](StateEntry.lean#L90)

Theorem

```lean
theorem st_exists :
    ∃ (X : Type) (K : X → X → X → Prop), st_input K ∧
      (∀ n, fold_record K n (st_input K)) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ st_test K y v) ∧
      (∀ S T : X → Prop, Batch S → (∃ x, S x) → Batch T →
        ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ ∀ t, T t → C t)
```

### [st_real](StateEntry.lean#L38)

Theorem

```lean
theorem st_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) ∧ ¬ st_input K
```

### [st_record](StateEntry.lean#L71)

Theorem

```lean
theorem st_record (n : Nat) :
    let R := fold_record K n
    st_input K ↔ R (st_input K) ∧ R (st_input K ↔ cl_datum K) ∧
      R (∃ e f o, pp_input K e f o) ∧
      R (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      R (∀ y, ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [st_skew](StateEntry.lean#L55)

Theorem

```lean
theorem st_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ joint_bound K e f o ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v) ∧ ¬ st_input K
```
