# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [focus-audit.json](focus-audit.json).

## ReturnFocusEdge

### [fc_minus](ReturnFocusEdge.lean#L37)

Theorem

```lean
theorem fc_minus (p : Spine Q e f o) (anc : Anchor Q e) (sq : SquareValue Q e f b)
    (ud : UnitFactor Q e f d) (db : Times Q e f d b a) (hit : Q e a) :
    b=e ∧ Plus Q e f e d o
```

### [fc_phase](ReturnFocusEdge.lean#L53)

Theorem

```lean
theorem fc_phase (p : Spine Q e f o) (anc : Anchor Q e)
    (d : sc_pair Q D D) (ei : D e i) (xy : D x y) (yz : D y z) (hit : Q z x) :
    Projective.pairing Q e x x e ∧ AxialPhase Q e f o i
```

## ReturnFocusAlgebra

### [fc_on_unit](ReturnFocusAlgebra.lean#L37)

Theorem

```lean
theorem fc_on_unit (p : Spine Q e f o) (sq : SquareValue Q e f b)
    (ud : UnitFactor Q e f d) (ua : UnitFactor Q e f a)
    (db : Times Q e f d b a) : d=a
```

### [fc_block](ReturnFocusAlgebra.lean#L49)

Theorem

```lean
theorem fc_block (p : Spine Q e f o) (adj : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (sq : SquareValue Q e f b) (comm : CommutesAt Q e f i d)
    (db : Times Q e f d b y) (ny : ¬ Origin Q y)
    (iy : Times Q e f i y u) (yj : Times Q e f y j u) : False
```

### [fc_centre](ReturnFocusAlgebra.lean#L64)

Theorem

```lean
theorem fc_centre (p : Spine Q e f o) (adj : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (block : ∀ {y u}, Times Q e f i y u → Times Q e f y j u → Origin Q y) :
    ScalarCentre Q e f i
```

### [fc_abelian](ReturnFocusAlgebra.lean#L93)

Theorem

```lean
theorem fc_abelian (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d b a)
    (phase : AxialPhase Q e f o i)
    (unit : ∀ {a b}, UnitFactor Q e f a → UnitFactor Q e f b → CommutesAt Q e f a b) :
    Abelian Q e f
```

## ReturnFocusQuiet

### [fc_quiet](ReturnFocusQuiet.lean#L37)

Theorem

```lean
theorem fc_quiet (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (ea : M e a) (fe : sx_quiet Q f e) : sx_quiet Q f a
```

### [fc_axis](ReturnFocusQuiet.lean#L45)

Definition

```lean
def fc_axis (Q : X → X → Prop) (e : X) :=
  sx_next Q (sx_quiet Q e) e ∧
    ∀ x, sx_next Q (sx_quiet Q e) x → ∀ a, Radial Q e a → Radial Q a x
```

### [fc_names](ReturnFocusQuiet.lean#L49)

Theorem

```lean
theorem fc_names (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (ax : fc_axis Q e) (cover : ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a) :
    ct_axis Q e o
```

### [fc_axis_of](ReturnFocusQuiet.lean#L66)

Theorem

```lean
theorem fc_axis_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_axis Q e
```

## ReturnFocusTurn

### [fc_turns](ReturnFocusTurn.lean#L37)

Definition

```lean
def fc_turns (Q : X → X → Prop) (e o : X) :=
  ∀ x, ∃ y T, Bridge Q Q T ∧ T x y ∧ Radial Q e y ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a ∧ rs_edge Q M N T
```

### [fc_orient](ReturnFocusTurn.lean#L41)

Theorem

```lean
theorem fc_orient (t : fc_turns Q e o) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y
```

### [fc_cover](ReturnFocusTurn.lean#L47)

Theorem

```lean
theorem fc_cover (t : fc_turns Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a
```

### [fc_probes](ReturnFocusTurn.lean#L53)

Theorem

```lean
theorem fc_probes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (t : fc_turns Q e o) :
    ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y
```

### [fc_turns_of](ReturnFocusTurn.lean#L74)

Theorem

```lean
theorem fc_turns_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_turns Q e o
```

## ReturnFocusGeometry

### [fc_local](ReturnFocusGeometry.lean#L36)

Definition

```lean
def fc_local (Q : X → X → Prop) (e o : X) :=
  (∀ a b, Radial Q e a → Q a b → Q b a) ∧
    ge_shift Q e o ∧ fc_axis Q e ∧ fc_turns Q e o
```

### [fc_sym](ReturnFocusGeometry.lean#L40)

Theorem

```lean
theorem fc_sym (h : fc_local Q e o) : ∀ x y, Q x y → Q y x
```

### [fc_distinct](ReturnFocusGeometry.lean#L48)

Theorem

```lean
theorem fc_distinct (h : fc_local Q e o) : e≠o
```

### [fc_local_of](ReturnFocusGeometry.lean#L56)

Theorem

```lean
theorem fc_local_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_local Q e o
```

### [fc_prepare](ReturnFocusGeometry.lean#L59)

Theorem

```lean
theorem fc_prepare (h : fc_local Q e o) :
    Origin Q o ∧ ¬ Origin Q e ∧ ct_axis Q e o ∧ sx_step Q e o ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [fc_rotations](ReturnFocusGeometry.lean#L74)

Theorem

```lean
theorem fc_rotations (sym : ∀ x y, Q x y → Q y x)
    (t : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y
```

## ReturnFocusPath

### [fc_path](ReturnFocusPath.lean#L36)

Definition

```lean
def fc_path (Q : X → X → Prop) (e a b : X) (D : X → X → Prop) :=
  ∃ U V z, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b a
```

### [fc_targets](ReturnFocusPath.lean#L42)

Definition

```lean
def fc_targets (Q : X → X → Prop) (e o : X) :=
  ∀ a h, Radial Q e a → Radial Q e h → a=o ∨ h=o ∨
    ∃ b k D C, fc_path Q e a b D ∧ fc_path Q e h k C ∧
      (b=e → k=e → rs_edge Q D D C)
```

### [fc_once](ReturnFocusPath.lean#L47)

Theorem

```lean
theorem fc_once (h : fc_targets Q e o) (ra : Radial Q e a) :
    a=o ∨ ∃ b D, fc_path Q e a b D
```

### [fc_once_of](ReturnFocusPath.lean#L54)

Theorem

```lean
theorem fc_once_of (g : ir_base Q e o) (c : sc_cycle Q e o) (ra : Radial Q e a) :
    a=o ∨ ∃ b D, fc_path Q e a b D
```

### [fc_targets_of](ReturnFocusPath.lean#L62)

Theorem

```lean
theorem fc_targets_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_targets Q e o
```

### [fc_sample](ReturnFocusPath.lean#L71)

Theorem

```lean
theorem fc_sample (p : Spine Q e f o) (h : fc_targets Q e o) :
    ex_sample Q (fun D => sc_pair Q D D)
```

## ReturnFocusLoop

### [fc_loop](ReturnFocusLoop.lean#L35)

Definition

```lean
def fc_loop (Q : X → X → Prop) :=
  ∃ D x y z, sc_pair Q D D ∧ D x y ∧ D y z ∧ Q z x
```

### [fc_loop_map](ReturnFocusLoop.lean#L40)

Theorem

```lean
theorem fc_loop_map (g : Bridge Q R G) (l : fc_loop Q) : fc_loop R
```

### [fc_loop_phase](ReturnFocusLoop.lean#L47)

Theorem

```lean
theorem fc_loop_phase (p : Spine Q e f o) (anc : Anchor Q e) (l : fc_loop Q) :
    ∃ i, AxialPhase Q e f o i
```

### [fc_loop_iff](ReturnFocusLoop.lean#L53)

Theorem

```lean
theorem fc_loop_iff (r : ReturnsAt K e f o) : fc_loop (Links K) ↔ ct_pair r.spine
```

### [fc_loop_of](ReturnFocusLoop.lean#L58)

Theorem

```lean
theorem fc_loop_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_loop Q
```

## ReturnFocusMap

### [fc_edge_map](ReturnFocusMap.lean#L36)

Theorem

```lean
theorem fc_edge_map (g : Bridge Q R G) (edge : rs_edge Q M N D) :
    rs_edge R (ir_push G M) (ir_push G N) (ir_push G D)
```

### [fc_path_map](ReturnFocusMap.lean#L48)

Theorem

```lean
theorem fc_path_map (g : Bridge Q R G) (de : G e E) (da : G a A)
    (db : G b B) (h : fc_path Q e a b D) : fc_path R E A B (ir_push G D)
```

### [fc_targets_map](ReturnFocusMap.lean#L54)

Theorem

```lean
theorem fc_targets_map (g : Bridge Q R G) (de : G e E) (dz : G o O)
    (pin : DistinctAxis Q e) (sep : ∀ a b, SameRow R a b → a=b)
    (h : fc_targets Q e o) : fc_targets R E O
```

## ReturnFocusLock

### [fc_path_value](ReturnFocusLock.lean#L35)

Theorem

```lean
theorem fc_path_value (p : Spine Q e f o) (anc : Anchor Q e) (h : fc_path Q e a b D) :
    SquareValue Q e f b ∧ sc_pair Q D D ∧
      ∃ d, D e d ∧ UnitFactor Q e f d ∧ Times Q e f d b a
```

### [fc_polar](ReturnFocusLock.lean#L44)

Theorem

```lean
theorem fc_polar (p : Spine Q e f o) (anc : Anchor Q e) (h : fc_targets Q e o) :
    ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d b a
```

### [fc_live](ReturnFocusLock.lean#L52)

Theorem

```lean
theorem fc_live (p : Spine Q e f o) (u : UnitFactor Q e f a) : ¬ Origin Q a
```

### [fc_lock](ReturnFocusLock.lean#L56)

Theorem

```lean
theorem fc_lock (p : Spine Q e f o) (anc : Anchor Q e)
    (h : fc_path Q e a b D) (u : UnitFactor Q e f a) :
    b=e ∧ sc_pair Q D D ∧ D e a
```

### [fc_commute](ReturnFocusLock.lean#L65)

Theorem

```lean
theorem fc_commute (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (sep : ∀ a b, SameRow Q a b → a=b) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : fc_targets Q e o) (ua : UnitFactor Q e f a) (ub : UnitFactor Q e f b) :
    CommutesAt Q e f a b
```

## ReturnFocusHeat

### [fc_units](ReturnFocusHeat.lean#L35)

Theorem

```lean
theorem fc_units (r : ReturnsAt K e f o) (d : sc_pair (Links K) D D)
    (m : sc_pair (Links K) M M) : rs_edge (Links K) D D M
```

### [fc_path_heat](ReturnFocusHeat.lean#L48)

Theorem

```lean
theorem fc_path_heat (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) (ra : Radial (Links K) e a) :
    a=o ∨ ∃ b D, fc_path (Links K) e a b D
```

### [fc_heat](ReturnFocusHeat.lean#L58)

Theorem

```lean
theorem fc_heat (r : ReturnsAt K e f o) :
    fc_targets (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [fc_round](ReturnFocusHeat.lean#L70)

Theorem

```lean
theorem fc_round (st : Start Q e f o) (h : fc_targets Q e o) (l : fc_loop Q) :
    rl_round Q e o
```

## ReturnFocusMarked

### [fc_input](ReturnFocusMarked.lean#L40)

Definition

```lean
def fc_input (Q : X → X → Prop) (e o : X) :=
  fc_local Q e o ∧ fc_targets Q e o ∧ fc_loop Q
```

### [fc_marked](ReturnFocusMarked.lean#L43)

Theorem

```lean
theorem fc_marked : fc_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [fc_residual](ReturnFocusMarked.lean#L62)

Theorem

```lean
theorem fc_residual : fc_input Q e o ↔ rs_input Q e o
```

### [fc_binary](ReturnFocusMarked.lean#L65)

Theorem

```lean
theorem fc_binary :
    (∃ e o, fc_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [fc_chart](ReturnFocusMarked.lean#L70)

Theorem

```lean
theorem fc_chart (r : ReturnsAt K e f o) :
    fc_input (Links K) e o ↔ fc_targets (Links K) e o ∧ fc_loop (Links K)
```

## ReturnFocusAxes

### [fc_access](ReturnFocusAxes.lean#L37)

Theorem

```lean
theorem fc_access (s : Equivalent Q (Links K)) (ho : Origin (Links K) o)
    (ax : AxisOrbit K e o) (rot : Orient K e) (ne : ¬ Origin (Links K) e)
    (nx : ¬ Origin (Links K) x) (r : Radial Q x t) :
    t=o ∨ ∃ M N, sc_pair Q M N ∧ M x t
```

### [fc_axes](ReturnFocusAxes.lean#L64)

Theorem

```lean
theorem fc_axes (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ f, (∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y) ∧
      (∀ t, Radial Q e t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M e t) ∧
      (∀ t, Radial Q f t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M f t)
```

## ReturnFocusTrace

### [fc_link](ReturnFocusTrace.lean#L37)

Definition

```lean
def fc_link (Q : X → X → Prop) (e a x y : X) :=
  Aligned Q x y ∧
    ∀ t, Q e t → Q x t → ∃ w, Aligned Q t w ∧ Q a w ∧ Q y w
```

### [fc_trace](ReturnFocusTrace.lean#L43)

Definition

```lean
def fc_trace (Q : X → X → Prop) (e a x y : X) :=
  (Origin Q x → Origin Q y) ∧ fc_link Q e a x y ∧
    ∀ u, (∃ t, Q e t ∧ Q u t) → ∃ v, fc_link Q e a u v ∧ fc_link Q u v x y
```

### [fc_link_of](ReturnFocusTrace.lean#L47)

Theorem

```lean
theorem fc_link_of (m : sc_pair Q M N) (ea : M e a) (xy : M x y) : fc_link Q e a x y
```

### [fc_trace_of](ReturnFocusTrace.lean#L53)

Theorem

```lean
theorem fc_trace_of (m : sc_pair Q M N) (ea : M e a) (xy : M x y) :
    fc_trace Q e a x y
```

### [fc_link_unique](ReturnFocusTrace.lean#L60)

Theorem

```lean
theorem fc_link_unique (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (ea : M e a) (row : SameRow Q b a)
    (xz : M x z) (h : fc_link Q e b x y) (share : ∃ t, Q e t ∧ Q x t) :
    SameRow Q y z
```

### [fc_trace_unique](ReturnFocusTrace.lean#L72)

Theorem

```lean
theorem fc_trace_unique (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (off : ¬ Aligned Q e f)
    (cover : ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a) (m : sc_pair Q M N)
    (ea : M e a) (xz : M x z) (h : fc_trace Q e a x y) : SameRow Q y z
```

## ReturnFocusAction

### [fc_exact](ReturnFocusAction.lean#L35)

Theorem

```lean
theorem fc_exact (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) (xz : M x z) (h : fc_trace Q e a x y) :
    SameRow Q y z
```

### [fc_aligned](ReturnFocusAction.lean#L43)

Theorem

```lean
theorem fc_aligned (r : SameRow Q x y) : Aligned Q a x ↔ Aligned Q a y
```

### [fc_line](ReturnFocusAction.lean#L47)

Theorem

```lean
theorem fc_line (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) : LineMotion Q (fc_trace Q e a)
```

### [fc_pair](ReturnFocusAction.lean#L58)

Theorem

```lean
theorem fc_pair (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) (eb : N e b) :
    sc_pair Q (fc_trace Q e a) (fc_trace Q e b)
```

### [fc_enlarge](ReturnFocusAction.lean#L72)

Theorem

```lean
theorem fc_enlarge {P T : X → X → Prop}
    (f : ∀ {x y}, M x y → P x y) (g : ∀ {x y}, N x y → T x y)
    {C : X → X → Prop} (d : ∀ {x y}, D x y → C x y)
    (h : rs_edge Q M N D) : rs_edge Q P T C
```

## ReturnFocusRead

### [fc_column](ReturnFocusRead.lean#L37)

Definition

```lean
def fc_column (Q : X → X → Prop) (e k a x y : X) :=
  ∀ i j, sc_pair Q (fc_trace Q e i) (fc_trace Q e j) →
    (ProbeHit Q (fc_trace Q e i) x k ↔ ProbeHit Q (fc_trace Q e i) y a)
```

### [fc_rotation](ReturnFocusRead.lean#L41)

Definition

```lean
def fc_rotation (Q : X → X → Prop) (e f a b x y : X) :=
  fc_column Q e e a x y ∧ fc_column Q e f b x y
```

### [fc_column_same](ReturnFocusRead.lean#L44)

Theorem

```lean
theorem fc_column_same (g : ir_base Q e o) (c : sc_cycle Q e o)
    (access : ∀ t, Radial Q k t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M k t)
    (l : fc_column Q e k a x z) (r : fc_column Q e k a y z) : Same Q k x y
```

### [fc_rotation_of](ReturnFocusRead.lean#L57)

Theorem

```lean
theorem fc_rotation_of (t : sc_turn Q D) (ea : D e a) (fb : D f b) (xy : D x y) :
    fc_rotation Q e f a b x y
```

### [fc_bridge](ReturnFocusRead.lean#L61)

Theorem

```lean
theorem fc_bridge (g : ir_base Q e o) (c : sc_cycle Q e o)
    (sep : ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y)
    (ax : ∀ t, Radial Q e t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M e t)
    (ay : ∀ t, Radial Q f t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M f t)
    (t : sc_turn Q D) (ea : D e a) (fb : D f b) :
    Bridge Q Q (fc_rotation Q e f a b)
```

## ReturnFocusDirections

### [fc_directions](ReturnFocusDirections.lean#L36)

Definition

```lean
def fc_directions (Q : X → X → Prop) (e o : X) :=
  ∃ f, ∀ x, ∃ y a b,
    let T := fc_rotation Q e f a b
    (∀ z, ∃ v, T z v) ∧ (∀ v, ∃ z, T z v) ∧
    (∀ {s t u v}, T s u → T t v → (Q s t ↔ Q u v)) ∧ T x y ∧ Radial Q e y ∧
    ∀ h, Radial Q e h → h=o ∨
      ∃ i, sc_pair Q (fc_trace Q e h) (fc_trace Q e i) ∧
        fc_trace Q e h e h ∧ rs_edge Q (fc_trace Q e h) (fc_trace Q e i) T
```

### [fc_directions_read](ReturnFocusDirections.lean#L45)

Theorem

```lean
theorem fc_directions_read (q : fc_directions Q e o) : fc_turns Q e o
```

### [fc_directions_of](ReturnFocusDirections.lean#L53)

Theorem

```lean
theorem fc_directions_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    fc_directions Q e o
```

## ReturnFocusPoints

### [fc_walk](ReturnFocusPoints.lean#L37)

Definition

```lean
def fc_walk (Q : X → X → Prop) (e a b d : X) :=
  ∃ z k, sc_pair Q (fc_trace Q e z) (fc_trace Q e k) ∧
    sc_pair Q (fc_trace Q e d) (fc_trace Q e d) ∧
    fc_trace Q e z e z ∧ fc_trace Q e k b z ∧ fc_trace Q e d b a
```

### [fc_points](ReturnFocusPoints.lean#L42)

Definition

```lean
def fc_points (Q : X → X → Prop) (e o : X) :=
  ∀ a h, Radial Q e a → Radial Q e h → a=o ∨ h=o ∨
    ∃ b k d j, fc_walk Q e a b d ∧ fc_walk Q e h k j ∧
      (b=e → k=e → rs_edge Q (fc_trace Q e d) (fc_trace Q e d) (fc_trace Q e j))
```

### [fc_double](ReturnFocusPoints.lean#L47)

Definition

```lean
def fc_double (Q : X → X → Prop) (e : X) :=
  ∃ d x y z, sc_pair Q (fc_trace Q e d) (fc_trace Q e d) ∧
    fc_trace Q e d x y ∧ fc_trace Q e d y z ∧ Q z x
```

### [fc_walk_read](ReturnFocusPoints.lean#L51)

Theorem

```lean
theorem fc_walk_read (h : fc_walk Q e a b d) : fc_path Q e a b (fc_trace Q e d)
```

### [fc_walk_of](ReturnFocusPoints.lean#L55)

Theorem

```lean
theorem fc_walk_of (g : ir_base Q e o) (c : sc_cycle Q e o)
    (w : fc_path Q e a b D) :
    ∃ d, fc_walk Q e a b d ∧ ∀ x y, D x y → fc_trace Q e d x y
```

### [fc_points_read](ReturnFocusPoints.lean#L64)

Theorem

```lean
theorem fc_points_read (h : fc_points Q e o) : fc_targets Q e o
```

### [fc_points_of](ReturnFocusPoints.lean#L70)

Theorem

```lean
theorem fc_points_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_points Q e o
```

### [fc_double_read](ReturnFocusPoints.lean#L80)

Theorem

```lean
theorem fc_double_read (h : fc_double Q e) : fc_loop Q
```

### [fc_double_of](ReturnFocusPoints.lean#L84)

Theorem

```lean
theorem fc_double_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_double Q e
```

## ReturnFocusSlide

### [fc_grid](ReturnFocusSlide.lean#L41)

Theorem

```lean
theorem fc_grid (g : Bridge Q R G) (de : G e E) (df : G f F)
    (da : Axial Q e R E G a A) (db : Axial Q e R E G b B) (dx : G x U)
    (grid : Grid Q e f a b x) : Grid R E F A B U
```

### [fc_plus](ReturnFocusSlide.lean#L51)

Theorem

```lean
theorem fc_plus (g : Bridge Q R G) (de : G e E) (df : G f F)
    (da : Axial Q e R E G a A) (db : Axial Q e R E G b B) (dc : Axial Q e R E G c C)
    (add : Plus Q e f a b c) : Plus R E F A B C
```

### [fc_add](ReturnFocusSlide.lean#L62)

Theorem

```lean
theorem fc_add (g : Bridge Q R G) (de : G e E) (df : G f F)
    (dx : G x U) (dy : G y V) (dz : G z W)
    (add : AddPoint Q e f x y z) : AddPoint R E F U V W
```

### [fc_slide](ReturnFocusSlide.lean#L75)

Theorem

```lean
theorem fc_slide (g : Bridge Q R G) (de : G e E) (df : G f F)
    (p : Spine R E F O) (dx : G x U) (dy : G y V) :
    AddPoint Q e f e x y ↔ IntrinsicSum R E U V
```

### [fc_parallel](ReturnFocusSlide.lean#L81)

Theorem

```lean
theorem fc_parallel (g : Bridge Q R G) (de : G e E) (df : G f F)
    (p : Spine R E F O) : Generation.Parallel Q (AddPoint Q e f e)
```

## ReturnFocusShift

### [fc_shift](ReturnFocusShift.lean#L39)

Definition

```lean
def fc_shift (Q : X → X → Prop) (e o : X) :=
  ∃ f a,
    (∀ x, ∃ y, AddPoint Q e f e x y) ∧
    (∀ y, ∃ x, AddPoint Q e f e x y) ∧
    (∀ {k x y u v}, ¬ Origin Q k → AddPoint Q e f e x u → AddPoint Q e f e y v →
      (Same Q k x y ↔ Same Q k u v)) ∧
    AddPoint Q e f e a o ∧ Q a e ∧ AddPoint Q e f e o e ∧
    (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, AddPoint Q e f e u v ∧ Q u t ∧ Q v t) ∧
    ∀ x y, AddPoint Q e f e x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### [fc_shift_of](ReturnFocusShift.lean#L49)

Theorem

```lean
theorem fc_shift_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_shift Q e o
```

### [fc_shift_read](ReturnFocusShift.lean#L80)

Theorem

```lean
theorem fc_shift_read (h : fc_shift Q e o) : ge_shift Q e o
```

## ReturnFocusBasis

### [fc_basis](ReturnFocusBasis.lean#L39)

Definition

```lean
def fc_basis (Q : X → X → Prop) (e o : X) :=
  (∀ a b, Radial Q e a → Q a b → Q b a) ∧
    fc_shift Q e o ∧ fc_axis Q e ∧ fc_directions Q e o ∧
    fc_points Q e o ∧ fc_double Q e
```

### [fc_unpack](ReturnFocusBasis.lean#L44)

Theorem

```lean
theorem fc_unpack (h : fc_basis Q e o) : fc_input Q e o
```

### [fc_iff](ReturnFocusBasis.lean#L48)

Theorem

```lean
theorem fc_iff : fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [fc_sentence](ReturnFocusBasis.lean#L55)

Definition

```lean
def fc_sentence (Q : X → X → Prop) := ∃ e o, fc_basis Q e o
```

### [fc_datum](ReturnFocusBasis.lean#L57)

Theorem

```lean
theorem fc_datum : fc_sentence Q ↔ ir_datum Q
```

### [fc_rebuild](ReturnFocusBasis.lean#L60)

Theorem

```lean
theorem fc_rebuild :
    fc_sentence Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [fc_recover](ReturnFocusBasis.lean#L64)

Theorem

```lean
theorem fc_recover (h : fc_basis Q e o) :
    e≠o ∧ Origin Q o ∧ (∀ x y, Q x y → Q y x) ∧
    rs_input Q e o ∧ (∀ M N, sc_pair Q M N → ge_cross Q e M N)
```

## ReturnFocusChart

### [fc_chart_exact](ReturnFocusChart.lean#L37)

Theorem

```lean
theorem fc_chart_exact (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) (xz : M x z) (h : fc_trace (Links K) e a x y) :
    SameRow (Links K) y z
```

### [fc_chart_line](ReturnFocusChart.lean#L48)

Theorem

```lean
theorem fc_chart_line (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) : LineMotion (Links K) (fc_trace (Links K) e a)
```

### [fc_chart_pair](ReturnFocusChart.lean#L56)

Theorem

```lean
theorem fc_chart_pair (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) (eb : N e b) :
    sc_pair (Links K) (fc_trace (Links K) e a) (fc_trace (Links K) e b)
```

### [fc_chart_walk](ReturnFocusChart.lean#L70)

Theorem

```lean
theorem fc_chart_walk (r : ReturnsAt K e f o) (w : fc_path (Links K) e a b D) :
    ∃ d, fc_walk (Links K) e a b d ∧ ∀ x y, D x y → fc_trace (Links K) e d x y
```

### [fc_point_heat](ReturnFocusChart.lean#L80)

Theorem

```lean
theorem fc_point_heat (r : ReturnsAt K e f o) :
    fc_points (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [fc_point_pair](ReturnFocusChart.lean#L93)

Theorem

```lean
theorem fc_point_pair (r : ReturnsAt K e f o) :
    fc_double (Links K) e ↔ ct_pair r.spine
```

## ReturnFocusSolution

### [fc_balance](ReturnFocusSolution.lean#L35)

Theorem

```lean
theorem fc_balance (r : ReturnsAt K e f o) :
    fc_basis (Links K) e o ↔ fc_points (Links K) e o ∧ fc_double (Links K) e
```

### [fc_solution](ReturnFocusSolution.lean#L42)

Theorem

```lean
theorem fc_solution (h : fc_basis Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧ ct_pair p ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I)
```

### [fc_feedback](ReturnFocusSolution.lean#L59)

Theorem

```lean
theorem fc_feedback (h : fc_basis Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ fc_basis (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) ∧
    ∀ n, fold_record K n (fc_basis Q e o ∧ (fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o) ∧
      fc_basis (Links K) e o ∧ (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

### [fc_example](ReturnFocusSolution.lean#L73)

Theorem

```lean
theorem fc_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      fc_basis Q e o ∧ Origin Q o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ fc_basis (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ct_pair (sx_dual st).1.spine ∧ ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (fc_basis Q e o ∧ (fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```

## ReturnFocusModels

### [fc_real](ReturnFocusModels.lean#L36)

Theorem

```lean
theorem fc_real :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b z : Y) (_r : ReturnsAt T a b z),
      fc_points (Links T) a z ∧ ¬ fc_double (Links T) a ∧
        ¬ fc_basis (Links T) a z
```

### [fc_gap](ReturnFocusModels.lean#L44)

Theorem

```lean
theorem fc_gap :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b z : Y) (_r : ReturnsAt T a b z),
      fc_double (Links T) a ∧ Expands T T ∧ History.Continues T a b z ∧
        ¬ fc_points (Links T) a z ∧ ¬ fc_basis (Links T) a z
```

## ReturnFocusPlain

### [fc_plain](ReturnFocusPlain.lean#L8)

Definition

```lean
def fc_plain {X : Type} (Q : X → X → Prop) : Prop :=
  let p0 (x0 x1 : X) : Prop :=
    ((x0 = x1) ∨ (¬ (∃ y0 : X, ((Q x0 y0) ∧ (Q x1 y0)))))
  let p1 (x0 x1 x2 : X) : Prop :=
    ((∀ y0 : X, ((p0 x0 y0) → ((Q x0 y0) ↔ (Q x1 y0)))) ∧ (∀ y0 : X, ((p0 x2 y0) → ((Q x2 y0) ↔ (Q x1 y0)))))
  let p2 (x0 x1 x2 x3 : X) : Prop :=
    ((p0 x0 x1) ∧ ((p0 x0 x2) ∧ ((∀ y0 : X, ((p0 x0 y0) → ((Q x1 y0) ↔ (Q x0 y0)))) ∧ (∃ y0 : X, (∃ y1 : X, ((p1 x0 y0 x3) ∧ ((p0 y0 y1) ∧ ((∀ y2 : X, ((p0 x0 y2) → ((Q x2 y2) ↔ (Q y1 y2)))) ∧ (∀ y2 : X, ((p0 x3 y2) → ((Q x0 y2) ↔ (Q y1 y2))))))))))))
  let p3 (x0 x1 x2 x3 x4 : X) : Prop :=
    ((p0 x0 x1) ∧ ((p0 x0 x2) ∧ ((∀ y0 : X, ((p0 x0 y0) → ((Q x1 y0) ↔ (Q x3 y0)))) ∧ (∃ y0 : X, (∃ y1 : X, ((p1 x0 y0 x4) ∧ ((p0 y0 y1) ∧ ((∀ y2 : X, ((p0 x0 y2) → ((Q x2 y2) ↔ (Q y1 y2)))) ∧ (∀ y2 : X, ((p0 x4 y2) → ((Q x3 y2) ↔ (Q y1 y2))))))))))))
  let p4 (x0 x1 x2 x3 x4 : X) : Prop :=
    ((p0 x0 x1) ∧ (∃ y0 : X, (∃ y1 : X, ((p3 x0 x2 x3 y0 x4) ∧ ((p1 x0 y1 x4) ∧ (∀ y2 : X, ((p0 y1 y2) → ((Q y0 y2) ↔ (Q x1 y2)))))))))
  let p5 (x0 x1 x2 x3 : X) : Prop :=
    (∃ y0 : X, (∃ y1 : X, (∃ y2 : X, (∃ y3 : X, (∃ y4 : X, (∃ y5 : X, ((p2 x0 y0 y1 x1) ∧ ((p3 x0 y2 y3 x2 x1) ∧ ((p4 x0 y4 y0 y2 x1) ∧ ((p4 x0 y5 y1 y3 x1) ∧ (p3 x0 y4 y5 x3 x1)))))))))))
  let p6 (x0 x1 : X) : Prop :=
    ((∀ y0 : X, (¬ (Q x0 y0))) → (∀ y0 : X, (¬ (Q x1 y0))))
  let p7 (x0 x1 : X) : Prop :=
    (∃ y0 : X, ((p0 x0 y0) ∧ (∀ y1 : X, ((Q y0 y1) ↔ (Q x1 y1)))))
  let p8 (x0 x1 x2 x3 : X) : Prop :=
    ((Q x0 x1) → (∃ y0 : X, ((p7 x1 y0) ∧ ((Q x2 y0) ∧ (Q x3 y0)))))
  let p9 (x0 x1 x2 x3 : X) : Prop :=
    ((p6 x0 x1) ∧ (((p7 x0 x1) ∧ (∀ y0 : X, ((Q x2 y0) → (p8 x0 y0 x3 x1)))) ∧ (∀ y0 : X, ((∃ y1 : X, ((Q x2 y1) ∧ (Q y0 y1))) → (∃ y1 : X, (((p7 y0 y1) ∧ (∀ y2 : X, ((Q x2 y2) → (p8 y0 y2 x3 y1)))) ∧ ((p7 x0 x1) ∧ (∀ y2 : X, ((Q y0 y2) → (p8 x0 y2 y1 x1))))))))))
  let p10 (x0 x1 : X) : Prop :=
    ((∀ y0 : X, (∃ y1 : X, (p9 y0 y1 x0 x1))) ∧ ((∀ y0 : X, (∃ y1 : X, (p9 y1 y0 x0 x1))) ∧ (∀ y0 : X, (∀ y1 : X, ((p9 y0 y1 x0 x1) → (∀ y2 : X, ((p7 y2 y0) ↔ (p7 y2 y1))))))))
  let p11 (x0 x1 x2 : X) : Prop :=
    ((p10 x0 x1) ∧ ((p10 x0 x2) ∧ (∀ y0 : X, (∀ y1 : X, (∀ y2 : X, (∀ y3 : X, ((p9 y0 y2 x0 x1) → ((p9 y1 y3 x0 x2) → ((Q y0 y1) ↔ (Q y2 y3))))))))))
  let p12 (x0 x1 x2 x3 x4 x5 : X) : Prop :=
    ((∀ y0 : X, (∀ y1 : X, ((p11 x0 y0 y1) → ((∃ y2 : X, (((p6 x0 y2) ∧ (((p7 x0 y2) ∧ (∀ y3 : X, ((Q x0 y3) → (p8 x0 y3 y0 y2)))) ∧ (∀ y3 : X, ((∃ y4 : X, ((Q x0 y4) ∧ (Q y3 y4))) → (∃ y4 : X, (((p7 y3 y4) ∧ (∀ y5 : X, ((Q x0 y5) → (p8 y3 y5 y0 y4)))) ∧ ((p7 x0 y2) ∧ (∀ y5 : X, ((Q y3 y5) → (p8 x0 y5 y4 y2)))))))))) ∧ (Q x1 y2))) ↔ (∃ y2 : X, ((p9 x2 y2 x0 y0) ∧ (Q x3 y2))))))) ∧ (∀ y0 : X, (∀ y1 : X, ((p11 x0 y0 y1) → ((∃ y2 : X, ((p9 x4 y2 x0 y0) ∧ (Q x1 y2))) ↔ (∃ y2 : X, ((p9 x5 y2 x0 y0) ∧ (Q x3 y2))))))))
  let p13 (x0 x1 : X) : Prop :=
    ((p6 x0 x1) ∧ (((p7 x0 x1) ∧ (∀ y0 : X, ((Q x0 y0) → ((Q x0 y0) → (∃ y1 : X, ((p7 y0 y1) ∧ ((Q x1 y1) ∧ (Q x1 y1)))))))) ∧ (∀ y0 : X, ((∃ y1 : X, ((Q x0 y1) ∧ (Q y0 y1))) → (∃ y1 : X, (((p7 y0 y1) ∧ (∀ y2 : X, ((Q x0 y2) → (p8 y0 y2 x1 y1)))) ∧ ((p7 x0 x1) ∧ (∀ y2 : X, ((Q y0 y2) → (p8 x0 y2 y1 x1))))))))))
  let p14 (x0 x1 : X) : Prop :=
    ((p10 x0 x1) ∧ ((p10 x0 x1) ∧ (∀ y0 : X, (∀ y1 : X, (∀ y2 : X, (∀ y3 : X, ((p9 y0 y2 x0 x1) → ((p9 y1 y3 x0 x1) → ((Q y0 y1) ↔ (Q y2 y3))))))))))
  let p15 (x0 x1 x2 x3 : X) : Prop :=
    (∃ y0 : X, (∃ y1 : X, ((p11 x0 y0 y1) ∧ ((p14 x0 x1) ∧ ((p13 x0 y0) ∧ ((p9 x2 y0 x0 y1) ∧ (p9 x2 x3 x0 x1)))))))
  (∃ y0 : X, (∃ y1 : X, ((∀ y2 : X, (∀ y3 : X, ((p0 y0 y2) → ((Q y2 y3) → (Q y3 y2))))) ∧ ((∃ y2 : X, (∃ y3 : X, ((∀ y4 : X, (∃ y5 : X, (p5 y0 y2 y4 y5))) ∧ ((∀ y4 : X, (∃ y5 : X, (p5 y0 y2 y5 y4))) ∧ ((∀ y4 : X, (∀ y5 : X, (∀ y6 : X, (∀ y7 : X, (∀ y8 : X, ((¬ (∀ y9 : X, (¬ (Q y4 y9)))) → ((p5 y0 y2 y5 y7) → ((p5 y0 y2 y6 y8) → ((∀ y9 : X, ((p0 y4 y9) → ((Q y5 y9) ↔ (Q y6 y9)))) ↔ (∀ y9 : X, ((p0 y4 y9) → ((Q y7 y9) ↔ (Q y8 y9))))))))))))) ∧ ((p5 y0 y2 y3 y1) ∧ ((Q y3 y0) ∧ ((∃ y4 : X, (∃ y5 : X, (∃ y6 : X, (∃ y7 : X, (∃ y8 : X, (∃ y9 : X, ((p2 y0 y4 y5 y2) ∧ ((p3 y0 y6 y7 y1 y2) ∧ ((p4 y0 y8 y4 y6 y2) ∧ ((p4 y0 y9 y5 y7 y2) ∧ (p2 y0 y8 y9 y2))))))))))) ∧ ((∀ y4 : X, ((∀ y5 : X, ((p0 y0 y5) → (¬ (Q y4 y5)))) → ((∃ y5 : X, (Q y5 y4)) → (∃ y5 : X, (∃ y6 : X, ((p5 y0 y2 y5 y6) ∧ ((Q y5 y4) ∧ (Q y6 y4)))))))) ∧ (∀ y4 : X, (∀ y5 : X, ((p5 y0 y2 y4 y5) → ((Q y4 y0) ∨ (∃ y6 : X, ((p0 y0 y6) ∧ (Q y5 y6)))))))))))))))) ∧ (((∃ y2 : X, ((¬ (∀ y3 : X, (¬ (Q y2 y3)))) ∧ ((∀ y3 : X, ((p0 y0 y3) → (¬ (Q y2 y3)))) ∧ (∀ y3 : X, ((p0 y2 y3) → (¬ (Q y0 y3))))))) ∧ (∀ y2 : X, ((∃ y3 : X, ((¬ (∀ y4 : X, (¬ (Q y3 y4)))) ∧ ((∀ y4 : X, ((p0 y0 y4) → (¬ (Q y3 y4)))) ∧ (∀ y4 : X, ((p0 y3 y4) → (¬ (Q y2 y4))))))) → (∀ y3 : X, ((p0 y0 y3) → (p0 y3 y2)))))) ∧ ((∃ y2 : X, (∀ y3 : X, (∃ y4 : X, (∃ y5 : X, (∃ y6 : X, ((∀ y7 : X, (∃ y8 : X, (p12 y0 y7 y5 y8 y2 y6))) ∧ ((∀ y7 : X, (∃ y8 : X, (p12 y0 y8 y5 y7 y2 y6))) ∧ ((∀ y7 : X, (∀ y8 : X, (∀ y9 : X, (∀ y10 : X, ((p12 y0 y7 y5 y9 y2 y6) → ((p12 y0 y8 y5 y10 y2 y6) → ((Q y7 y8) ↔ (Q y9 y10)))))))) ∧ ((p12 y0 y3 y5 y4 y2 y6) ∧ ((p0 y0 y4) ∧ (∀ y7 : X, ((p0 y0 y7) → ((y7 = y1) ∨ (∃ y8 : X, ((p11 y0 y7 y8) ∧ ((p13 y0 y7) ∧ (∃ y9 : X, (∃ y10 : X, (∃ y11 : X, (∃ y12 : X, ((Q y9 y10) ∧ ((∃ y13 : X, ((p9 y9 y13 y0 y7) ∧ (p12 y0 y13 y5 y11 y2 y6))) ∧ ((∃ y13 : X, ((p12 y0 y10 y5 y13 y2 y6) ∧ (p9 y13 y12 y0 y8))) ∧ (Q y11 y12)))))))))))))))))))))))) ∧ ((∀ y2 : X, (∀ y3 : X, ((p0 y0 y2) → ((p0 y0 y3) → ((y2 = y1) ∨ ((y3 = y1) ∨ (∃ y4 : X, (∃ y5 : X, (∃ y6 : X, (∃ y7 : X, ((p15 y0 y6 y4 y2) ∧ ((p15 y0 y7 y5 y3) ∧ ((y4 = y0) → ((y5 = y0) → (∃ y8 : X, (∃ y9 : X, (∃ y10 : X, (∃ y11 : X, ((Q y8 y9) ∧ ((∃ y12 : X, ((p9 y8 y12 y0 y6) ∧ (p9 y12 y10 y0 y7))) ∧ ((∃ y12 : X, ((p9 y9 y12 y0 y7) ∧ (p9 y12 y11 y0 y6))) ∧ (Q y10 y11)))))))))))))))))))))) ∧ (∃ y2 : X, (∃ y3 : X, (∃ y4 : X, (∃ y5 : X, ((p14 y0 y2) ∧ ((p9 y3 y4 y0 y2) ∧ ((p9 y4 y5 y0 y2) ∧ (Q y5 y3)))))))))))))))
```

## ReturnFocusLiteral

### [fc_literal](ReturnFocusLiteral.lean#L37)

Theorem

```lean
theorem fc_literal : fc_plain Q = fc_sentence Q
```

### [fc_equivalence](ReturnFocusLiteral.lean#L39)

Theorem

```lean
theorem fc_equivalence : fc_plain Q ↔ ir_datum Q
```

### [fc_complete_table](ReturnFocusLiteral.lean#L41)

Theorem

```lean
theorem fc_complete_table : fc_plain Q ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [fc_fold](ReturnFocusLiteral.lean#L47)

Theorem

```lean
theorem fc_fold (h : fc_plain Q) :
    ∃ e o, let K := Dual Q e true
      fc_basis Q e o ∧ Equivalent Q (Links K) ∧ fc_plain (Links K) ∧
      Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      Agree (ReadQ K) (Projective.quadrance Q e true) ∧
      Agree (ReadS K) (Projective.spread Q e true) ∧
      ∀ n, fold_record K n (fc_plain Q ∧ fc_plain (Links K) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), fc_plain R ↔ ir_datum R) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

### [fc_exists](ReturnFocusLiteral.lean#L65)

Theorem

```lean
theorem fc_exists : ∃ (Y : Type) (R : Y → Y → Prop), fc_plain R
```
