# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [local-audit.json](local-audit.json).

## LocalScan

### [lg_address](LocalScan.lean#L68)

Theorem

```lean
theorem lg_address (edge : Links K e t) (pt : Partner K e t)
    (flat : ∀ u, Links K e u → Aligned (Links K) e u)
    (p : SymmetryPairing K e x e y) (py : Partner K e y) :
    Aligned (Links K) e x
```

### [lg_move](LocalScan.lean#L62)

Theorem

```lean
theorem lg_move (edge : Links K e t) (pt : Partner K e t)
    (px : Partner K e x) : ∃ v, Partner K e v ∧ Links K x v
```

### [lg_near](LocalScan.lean#L36)

Definition

```lean
def lg_near (K : X → X → X → Prop) (e : X) :=
  ∀ x, Links K e x → ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y
```

### [lg_outside](LocalScan.lean#L80)

Theorem

```lean
theorem lg_outside (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (nc : Varies K)
    (flat : ∀ u, Links K e u → Aligned (Links K) e u) : ¬ Partner K e o
```

### [lg_scan](LocalScan.lean#L41)

Theorem

```lean
theorem lg_scan (s : Productive K e f o) :
    (∀ D, Transport K D → ∀ x y, D x y → SameRow (Links K) x y) ∨
      ∃ z, Origin (Links K) z
```

### [lg_transfer](LocalScan.lean#L56)

Theorem

```lean
theorem lg_transfer (flat : ∀ u, Links K e u → Aligned (Links K) e u)
    (p : Partner K e t) (q : Links K t x) : Aligned (Links K) e x
```

## LocalOrigin

### [lg_off_axis](LocalOrigin.lean#L55)

Theorem

```lean
theorem lg_off_axis (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (nc : Varies K) :
    ¬ ∀ u, Links K e u → Aligned (Links K) e u
```

### [lg_quiet](LocalOrigin.lean#L34)

Theorem

```lean
theorem lg_quiet (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (out : ¬ Partner K e o)
    (a : Aligned (Links K) e o) {v : X} (pv : Partner K e v) : ¬ Links K o v
```

### [lg_silent](LocalOrigin.lean#L91)

Theorem

```lean
theorem lg_silent (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t)
    (nc : Varies K) (near : lg_near K e) : Origin (Links K) o
```

## LocalRotationMove

### [lr_address](LocalRotationMove.lean#L83)

Theorem

```lean
theorem lr_address (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (et : Links K e t) (pt : Partner K e t) (test : lg_near K e)
    (addr : Address K e x) : lr_reaches K e x ∨ Same (Links K) e x o
```

### [lr_chain](LocalRotationMove.lean#L38)

Theorem

```lean
theorem lr_chain (c : Coupled K D) (dx : D x y) (hy : lr_reaches K e y) :
    lr_reaches K e x
```

### [lr_onward](LocalRotationMove.lean#L74)

Theorem

```lean
theorem lr_onward (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (test : lg_near K e) (r : lr_reaches K e y) (hit : Links K x y) :
    lr_reaches K e x
```

### [lr_partner](LocalRotationMove.lean#L55)

Theorem

```lean
theorem lr_partner (test : lg_near K e) (p : Partner K e a) (hit : Links K x a) :
    lr_reaches K e x
```

### [lr_push](LocalRotationMove.lean#L65)

Theorem

```lean
theorem lr_push (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (r : lr_reaches K e x) (hit : Links K x t) :
    ∃ y D, Coupled K D ∧ D x y ∧ Partner K e y
```

### [lr_reaches](LocalRotationMove.lean#L35)

Definition

```lean
def lr_reaches (K : X → X → X → Prop) (e x : X) :=
  ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y
```

## LocalRotationRead

### [lr_from_hit](LocalRotationRead.lean#L85)

Theorem

```lean
theorem lr_from_hit (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : RawOrient K e
```

### [lr_global](LocalRotationRead.lean#L59)

Theorem

```lean
theorem lr_global (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (c : Coupled K D) (fu : D f u)
    (pu : Partner K e u) : RawOrient K e
```

### [lr_iff](LocalRotationRead.lean#L98)

Theorem

```lean
theorem lr_iff (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (et : Links K e t) (pt : Partner K e t) (nc : Varies K) :
    RawOrient K e ↔ lg_near K e
```

### [lr_orient](LocalRotationRead.lean#L92)

Theorem

```lean
theorem lr_orient (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) (et : Links K e t)
    (pt : Partner K e t) (test : lg_near K e) : RawOrient K e
```

### [lr_second](LocalRotationRead.lean#L37)

Theorem

```lean
theorem lr_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f
```

## LocalReflection

### [lr_edges](LocalReflection.lean#L109)

Theorem

```lean
theorem lr_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (loc : lr_patch K e f) : LocalEdges K e f
```

### [lr_extend](LocalReflection.lean#L94)

Theorem

```lean
theorem lr_extend (loc : lr_patch K e f) (m : LinkedPair K M N) (ia : M i a)
    (mark : i=e ∨ i=f) (xa : Links K x a) (xz : Links K x z) :
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w
```

### [lr_fhit](LocalReflection.lean#L39)

Theorem

```lean
theorem lr_fhit (et : Links K e t) (loc : lr_patch K e f) :
    ∃ y, Links K y f
```

### [lr_marked](LocalReflection.lean#L71)

Theorem

```lean
theorem lr_marked (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    ∃ a, (Partner K e a ∨ Partner K f a) ∧ Links K x a
```

### [lr_patch](LocalReflection.lean#L35)

Definition

```lean
def lr_patch (K : X → X → X → Prop) (e f : X) :=
  ∀ x z, Links K x z → (Links K e x ∨ Links K f x) →
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w
```

### [lr_pull](LocalReflection.lean#L62)

Theorem

```lean
theorem lr_pull (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (xv : D x v) (pa : Partner K e a) (va : Links K v a) :
    ∃ b, Partner K f b ∧ Links K x b
```

### [lr_touch](LocalReflection.lean#L46)

Theorem

```lean
theorem lr_touch (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (et : Links K e t) (pt : Partner K e t) (addr : Address K e x) : (∃ u, Partner K e u ∧ Links K x u) ∨ Same (Links K) e x o
```

## LocalReflectionOne

### [lr_cross](LocalReflectionOne.lean#L45)

Theorem

```lean
theorem lr_cross (ho : Origin (Links K) o) (s : Productive K e f o)
    (ay : Aligned (Links K) f y) : ¬ Links K e y
```

### [lr_cross_all](LocalReflectionOne.lean#L52)

Theorem

```lean
theorem lr_cross_all (ho : Origin (Links K) o) (s : Productive K e f o)
    (ay : Aligned (Links K) f y) (px : Partner K e x) : ¬ Links K y x
```

### [lr_first](LocalReflectionOne.lean#L35)

Definition

```lean
def lr_first (K : X → X → X → Prop) (e f : X) :=
  ∀ x z, Links K e x → Links K x z →
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w
```

### [lr_first_edges](LocalReflectionOne.lean#L153)

Theorem

```lean
theorem lr_first_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (loc : lr_first K e f) : LocalEdges K e f
```

### [lr_first_extend](LocalReflectionOne.lean#L138)

Theorem

```lean
theorem lr_first_extend (loc : lr_first K e f) (pa : Partner K e a)
    (xa : Links K x a) (xz : Links K x z) :
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w
```

### [lr_first_hit](LocalReflectionOne.lean#L39)

Theorem

```lean
theorem lr_first_hit (et : Links K e t) (loc : lr_first K e f) :
    ∃ y, Links K y f
```

### [lr_first_iff](LocalReflectionOne.lean#L174)

Theorem

```lean
theorem lr_first_iff (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) : LocalEdges K e f ↔ lr_first K e f
```

### [lr_other](LocalReflectionOne.lean#L69)

Theorem

```lean
theorem lr_other (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o) (et : Links K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (quiet : ∀ a, Partner K e a → ¬ Links K x a) : Aligned (Links K) f x
```

### [lr_pin](LocalReflectionOne.lean#L98)

Theorem

```lean
theorem lr_pin (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o) (et : Links K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (loc : lr_first K e f) : ReflectsAt K e f e f
```

### [lr_read](LocalReflectionOne.lean#L58)

Theorem

```lean
theorem lr_read (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (p : SymmetryPairing K e x e a) : Same (Links K) e x a
```

### [lr_split](LocalReflectionOne.lean#L116)

Theorem

```lean
theorem lr_split (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    (∃ a, Partner K e a ∧ Links K x a) ∨ Partner K f x
```

## LocalProbe

### [lg_exclude](LocalProbe.lean#L36)

Theorem

```lean
theorem lg_exclude (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (nc : Varies K) : ¬ Links K e o
```

### [lg_prepare](LocalProbe.lean#L80)

Theorem

```lean
theorem lg_prepare (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (near : lg_near K e) (ex : Links K e x)
    (many : ∃ a b : X, a≠b) :
    Origin (Links K) o ∧ RawOrient K e ∧ ∃ t, Partner K e t ∧ Links K e t
```

### [lg_probe](LocalProbe.lean#L67)

Theorem

```lean
theorem lg_probe (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (nc : Varies K) (ex : Links K e x) :
    ∃ t, Partner K e t ∧ Links K e t
```

## LocalRepeat

### [lg_axis](LocalRepeat.lean#L63)

Theorem

```lean
theorem lg_axis (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (ho : Origin (Links K) o) (ne : ¬ Origin (Links K) e) : AxisOrbit K e o
```

### [lg_cover](LocalRepeat.lean#L41)

Theorem

```lean
theorem lg_cover (rep : lg_repeat K e o) : AxisCover K e o
```

### [lg_history](LocalRepeat.lean#L81)

Theorem

```lean
theorem lg_history (r : ReturnsAt K e f o) :
    lg_repeat K e o ↔ script_sign_history K
```

### [lg_repeat](LocalRepeat.lean#L37)

Definition

```lean
def lg_repeat (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Aligned (Links K) e x → x=o ∨ ∃ z, ∀ y,
    (∃ M N, LinkedPair K M N ∧ M e z ∧ M z y) ↔ y=x
```

### [lg_replace](LocalRepeat.lean#L50)

Theorem

```lean
theorem lg_replace (g : OrbitEquation K e f o)
    (m : LinkedPair K M N) (ez : M e z) (zx : M z x)
    (row : SameRow (Links K) x y) :
    ∃ U V, LinkedPair K U V ∧ U e z ∧ U z y
```

### [lg_single](LocalRepeat.lean#L74)

Theorem

```lean
theorem lg_single (r : ReturnsAt K e f o)
    {U V : X → X → Prop} (m : LinkedPair K M N) (n : LinkedPair K U V)
    (ez : M e z) (ez' : U e z) (zx : M z x) (zy : U z y) : y=x
```

## LocalGlue

### [lg_contacts](LocalGlue.lean#L35)

Theorem

```lean
theorem lg_contacts (axis : AxisOrbit K e o) (ho : Origin (Links K) o)
    (pt : Partner K e t) (et : Links K e t) : ContactTest K e o
```

### [lg_exchange](LocalGlue.lean#L77)

Theorem

```lean
theorem lg_exchange (h : ContactTest K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (rot : Orient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Bridge (Links K) (Links K) (ReflectsAt K e f)
```

### [lg_glue](LocalGlue.lean#L57)

Theorem

```lean
theorem lg_glue (h : ContactTest K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (rot : Orient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o)
    (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) : SameRow (Links K) y z
```

### [lg_return](LocalGlue.lean#L98)

Theorem

```lean
theorem lg_return (g : OrbitEquation K e f o) (axis : AxisOrbit K e o)
    (ho : Origin (Links K) o) (pt : Partner K e t) (et : Links K e t)
    (raw : RawOrient K e) (loc : LocalEdges K e f) : ReturnsAt K e f o
```

### [lg_rows](LocalGlue.lean#L46)

Theorem

```lean
theorem lg_rows (h : ContactTest K e o) (ho : Origin (Links K) o)
    (a : Orient K e) (x : X) : Origin (Links K) x ∨ ∃ y, Links K x y
```

## LocalPredecessor

### [lg_active](LocalPredecessor.lean#L51)

Theorem

```lean
theorem lg_active (s : Productive K e f o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o)
    (many : ∃ a b : X, a≠b) : ¬ Origin (Links K) e
```

### [lg_predecessor](LocalPredecessor.lean#L92)

Theorem

```lean
theorem lg_predecessor (r : ReturnsAt K e f o) (sl : Slide (Links K) f M)
    (me : M o e) (mo : M x o) : K x e o
```

### [lg_radial](LocalPredecessor.lean#L86)

Theorem

```lean
theorem lg_radial (g : OrbitEquation K e f o) (cell : K x y z) : Radial (Links K) e z
```

### [lg_start](LocalPredecessor.lean#L37)

Theorem

```lean
theorem lg_start (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f) (nc : Varies K) (ex : Links K e x) :
    ReturnsAt K e f o ∧ script_sign_history K
```

### [lg_weak](LocalPredecessor.lean#L76)

Theorem

```lean
theorem lg_weak (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f)
    (pop : Seed.Populated K) (many : ∃ a b : X, a≠b) :
    ¬¬ (ReturnsAt K e f o ∧ script_sign_history K)
```

## LocalColumn

### [lg_close](LocalColumn.lean#L63)

Theorem

```lean
theorem lg_close (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f) (many : ∃ a b : X, a≠b)
    (addr : ∀ x, Address K e x) (sl : Slide (Links K) f M) (me : M o e)
    (mo : M x o) (cell : K x e z) : ReturnsAt K e f o ∧ script_sign_history K
```

### [lg_column](LocalColumn.lean#L77)

Definition

```lean
def lg_column (K : X → X → X → Prop) (e f o : X) :=
  (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z) ∧ OrbitEquation K e f o ∧
  lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f
```

### [lg_column_iff](LocalColumn.lean#L81)

Theorem

```lean
theorem lg_column_iff : lg_column K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K
```

### [lg_constant](LocalColumn.lean#L36)

Theorem

```lean
theorem lg_constant (g : OrbitEquation K e f o) (pop : Seed.Populated K)
    (ho : Origin (Links K) o) (addr : ∀ x, Address K e x) : ConstantRow K o e
```

### [lg_value](LocalColumn.lean#L49)

Theorem

```lean
theorem lg_value (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (sl : Slide (Links K) f M) (me : M o e) (mo : M x o)
    (cell : K x e z) : z=o
```

## LocalExpansion

### [lg_partial](LocalExpansion.lean#L61)

Theorem

```lean
theorem lg_partial (g : OrbitEquation K e f o)
    (many : ∃ a b : X, a≠b) (rows : ∀ u, ∃ v w, K u v w)
    (rep : lg_repeat K e o) (near : lg_near K e) (loc : lr_first K e f) :
    Origin (Links K) o ∧ ConstantRow K o e ∧ AxisOrbit K e o ∧
    (∀ x y a b, K x y a → K x y b → a=b) ∧
    (¬¬ (ReturnsAt K e f o ∧ script_sign_history K)) ∧
    ∃ M x, Slide (Links K) f M ∧ M o e ∧ M x o ∧
      (¬¬ K x e o) ∧
      ((∃ z, K x e z) ↔ lg_column K e f o)
```

### [lg_stable](LocalExpansion.lean#L36)

Theorem

```lean
theorem lg_stable (axis : AxisOrbit K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (ax : Aligned (Links K) e x)
    (ay : Aligned (Links K) e y) (nn : ¬ x≠y) : x=y
```

### [lg_unique](LocalExpansion.lean#L50)

Theorem

```lean
theorem lg_unique (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (first : K x y a) (second : K x y b) : a=b
```

## LocalFinite

### [lg_edge](LocalFinite.lean#L68)

Theorem

```lean
theorem lg_edge (g : OrbitEquation K e f o) (axis : AxisCover K e o)
    (row : ConstantRow K o e) (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (sl : Slide (Links K) f M) (me : M o e) (mo : M x o)
    (small : Batch (Growth.Step K (fun y => y=e ∨ y=x))) : ∃ t, Links K e t
```

### [lg_exact](LocalFinite.lean#L111)

Theorem

```lean
theorem lg_exact : lg_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K
```

### [lg_find](LocalFinite.lean#L50)

Theorem

```lean
theorem lg_find (g : OrbitEquation K e f o)
    (axis : AxisCover K e o) (ho : Origin (Links K) o) (ne : ¬ Origin (Links K) e)
    {S : X → Prop} (small : Batch (Growth.Step K S)) (old : ¬ S o)
    (nn : ¬¬ Growth.Step K S o) : ∃ a b, S a ∧ S b ∧ K a b o
```

### [lg_finite](LocalFinite.lean#L125)

Theorem

```lean
theorem lg_finite : lg_input K e f o ↔ lg_column K e f o
```

### [lg_frame](LocalFinite.lean#L128)

Theorem

```lean
theorem lg_frame : lg_input K e f o ↔ mf_input K e f o
```

### [lg_input](LocalFinite.lean#L107)

Definition

```lean
def lg_input (K : X → X → X → Prop) (e f o : X) :=
  Expands K (SaturatedRead K e f (JointRead K e f o)) ∧
  lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f
```

### [lg_miss](LocalFinite.lean#L36)

Theorem

```lean
theorem lg_miss (r : ReturnsAt K e f o) (sl : Slide (Links K) f M)
    (me : M o e) (mo : M x o) : x≠o ∧ ¬ K x x o
```

### [lg_pairs](LocalFinite.lean#L89)

Theorem

```lean
theorem lg_pairs :
    ((∃ a b : X, a≠b) ∧ (∀ u, ∃ v w, K u v w) ∧
      (∀ x, Batch (Growth.Step K (fun y => y=e ∨ y=x))) ∧
      OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f) ↔
      ReturnsAt K e f o ∧ script_sign_history K
```

### [lg_unmarked](LocalFinite.lean#L131)

Theorem

```lean
theorem lg_unmarked :
    (∃ e f o, lg_input K e f o) ↔ WholeComparison K ∧ script_sign_history K
```

## LocalEntry

### [lg_exists](LocalEntry.lean#L75)

Theorem

```lean
theorem lg_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X), lg_input K e f o ∧
      (∀ x y, ∃ z, K x y z) ∧ (∀ x y a b, K x y a → K x y b → a=b) ∧
      (∀ n, fold_record K n (lg_input K e f o)) ∧ ¬ Repeat.Law K e f o
```

### [lg_function](LocalEntry.lean#L44)

Theorem

```lean
theorem lg_function (k : X → X → X) (e f o : X) :
    let A := fun x y z => k x y=z
    ((∃ a b : X, a≠b) ∧ OrbitEquation A e f o ∧ lg_repeat A e o ∧
      lg_near A e ∧ lr_first A e f) ↔ ReturnsAt A e f o ∧ script_sign_history A
```

### [lg_gap](LocalEntry.lean#L87)

Theorem

```lean
theorem lg_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x y, ∃ z, K x y z) ∧ ReturnsAt K e f o ∧
      Expands K (SaturatedRead K e f (JointRead K e f o)) ∧
      lg_near K e ∧ lr_first K e f ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ ordered_cycle K ∧ ¬ lg_repeat K e o
```

### [lg_record](LocalEntry.lean#L52)

Theorem

```lean
theorem lg_record (n : Nat) :
    let R := fold_record K n
    lg_input K e f o ↔
     R (Expands K (SaturatedRead K e f (JointRead K e f o))) ∧
     R (∀ x, ∃ z, K x e z) ∧ R (OrbitEquation K e f o) ∧ R (lg_repeat K e o) ∧
     R (lg_near K e) ∧ R (lr_first K e f) ∧
     R (Start (Links K) e f o) ∧ R (Expands K K) ∧
     R (lg_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
     R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [lg_table](LocalEntry.lean#L36)

Theorem

```lean
theorem lg_table (all : ∀ x y, ∃ z, K x y z) :
    ((∃ a b : X, a≠b) ∧ OrbitEquation K e f o ∧ lg_repeat K e o ∧
      lg_near K e ∧ lr_first K e f) ↔ ReturnsAt K e f o ∧ script_sign_history K
```

## LocalNull

### [lg_trivial](LocalNull.lean#L37)

Theorem

```lean
theorem lg_trivial :
    let K := fun (_ _ _ : Unit) => True
    (¬ ∃ a b : Unit, a≠b) ∧ (∀ x, ∃ z, K x () z) ∧ OrbitEquation K () () () ∧
      lg_repeat K () () ∧ lg_near K () ∧ lr_first K () () ∧
      ¬ ∃ e f o, ReturnsAt K e f o
```

## LocalWords

### [lg_factor](LocalWords.lean#L82)

Theorem

```lean
theorem lg_factor (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    (as' : List A) (x : W) :
    let p := r.spine
    let G := fun a : A => cond a.1 (ordered_compact p (ordered_scale p i a.2)) (ordered_boost p a.2)
    let B := fun a : A => ordered_boost p a.2
    let factor := fun (a : A) (b : Rc) => cond a.1 (mul p i b) b
    ordered_eq3 (as'.foldr G x) (ordered_act p (as'.foldr factor E) (as'.foldr B x))
```

### [lg_reverse](LocalWords.lean#L51)

Theorem

```lean
theorem lg_reverse (r : ReturnsAt K e f o)
    (G : A → W → W) (g : ∀ a x y, joint_read r.spine a.1 x (G a x) y (G a y))
    (as' : List A) (x y : W) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let rev := as'.foldl (fun u a => G a u) y
    let minusP := as'.foldr (fun a b => cond a.1 (!b) b) false
    let minusN := as'.foldr (fun a b => cond a.1 b (!b)) false
    eqc (P (as'.foldr G x) y) (cond minusP (neg p (P x rev)) (P x rev)) ∧
    eqc (N (as'.foldr G x) y) (cond minusN (neg p (N x rev)) (N x rev))
```

## LocalOperators

### [lg_geometry](LocalOperators.lean#L106)

Theorem

```lean
theorem lg_geometry (d : lg_input K e f o) :
    let Q := Links K
    let L := Dual Q e false
    Start Q e f o ∧ pr_basis Q e f o ∧ Partners K L e f o ∧
    sd_reproduce K L ∧ contact_least Q K e f o ∧ Expands K K ∧
    joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

### [lg_operators](LocalOperators.lean#L51)

Theorem

```lean
theorem lg_operators (d : lg_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let H := ordered_h p
      let P := joint_positive p
      let N := joint_negative p
      ¬ ordered_eq2 (E,Z p) (Z p,Z p) ∧
      (¬ ∀ u v, Adjoint (Links K) e f u v → u=v) ∧
      ∃ i : Rc, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        let G := fun a : A => cond a.1 (ordered_compact p (ordered_scale p i a.2)) (ordered_boost p a.2)
        (∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
          let w := ordered_scale p i v
          (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
          eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v) ∧
          eqc (ordered_split_trace p (H v w)) (Z p) ∧ ¬ eqc (H v w) (Z p) ∧
          (∀ x, ordered_eq3 (G (true,v) x) (ordered_act p i (G (false,v) x))) ∧
          ∀ c s : Bool, let D := G (c,v)
            ((∀ x y, eqc (P (D x) y) (cond s (neg p (P x (D y))) (P x (D y)))) ↔ s=c) ∧
            ((∀ x y, eqc (N (D x) y) (cond s (neg p (N x (D y))) (N x (D y)))) ↔ s=(!c))) ∧
        ∀ (as' : List A) (x y : W),
          let rev := as'.foldl (fun u a => G a u) y
          let minusP := as'.foldr (fun a b => cond a.1 (!b) b) false
          let minusN := as'.foldr (fun a b => cond a.1 b (!b)) false
          let factor := fun (a : A) (b : Rc) => cond a.1 (mul p i b) b
          let B := fun a : A => ordered_boost p a.2
          eqc (P (as'.foldr G x) y) (cond minusP (neg p (P x rev)) (P x rev)) ∧
          eqc (N (as'.foldr G x) y) (cond minusN (neg p (N x rev)) (N x rev)) ∧
          ordered_eq3 (as'.foldr G x) (ordered_act p (as'.foldr factor E) (as'.foldr B x))
```

## LocalWitness

### [lg_witness](LocalWitness.lean#L50)

Theorem

```lean
theorem lg_witness :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b c : Y), lg_input T a b c ∧
      ∃ r : ReturnsAt T a b c, let p := r.spine
        let one := polar_code_one (Links T) a
        let v := (one,Z p)
        let base := (one,Z p,Z p)
        let zero := (Z p,Z p,Z p)
        let P := joint_positive p
        let N := joint_negative p
        ∃ i, ordered_phase p i ∧
          let B := ordered_boost p v
          let C := ordered_compact p (ordered_scale p i v)
          ¬ ordered_eq3 (B base) zero ∧ ¬ ordered_eq3 (C base) zero ∧
          ¬ ordered_eq3 (B base) (C base) ∧
          (∀ x y, eqc (P (B x) y) (P x (B y)) ∧ eqc (P (C x) y) (neg p (P x (C y))) ∧
            eqc (N (B x) y) (neg p (N x (B y))) ∧ eqc (N (C x) y) (N x (C y))) ∧
          ∀ x, ordered_eq3 (C x) (ordered_act p i (B x)) ∧
            ordered_eq3 (C (B x)) (B (C x)) ∧
            ordered_eq3 (C (C x)) (ordered_act p (neg p one) (B (B x)))
```
