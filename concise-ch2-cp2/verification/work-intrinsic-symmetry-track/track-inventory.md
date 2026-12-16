# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [track-audit.json](track-audit.json).

## SymmetryTrackNecessary

### [sn_align](SymmetryTrackNecessary.lean#L53)

Theorem

```lean
theorem sn_align (s : Start Q e f o) :
    ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y
```

### [sn_build](SymmetryTrackNecessary.lean#L33)

Theorem

```lean
theorem sn_build (s : Start Q e f o) :
    ReturnsAt (Build Q e f o) e f o ∧ Equivalent Q (Links (Build Q e f o))
```

### [sn_joint](SymmetryTrackNecessary.lean#L61)

Theorem

```lean
theorem sn_joint (s : Start Q e f o) :
    ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y
```

### [sn_start](SymmetryTrackNecessary.lean#L40)

Theorem

```lean
theorem sn_start (s : Start Q e f o) :
    (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧
      (∃ M, Slide Q f M ∧ M o e ∧ ∀ x, M x o → Q x e) ∧
      (∀ x, br_axis Q e x) ∧ rl_patch Q e f ∧ rl_once Q e o
```

## SymmetryTrackEdges

### [sx_edges](SymmetryTrackEdges.lean#L36)

Definition

```lean
def sx_edges (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ (Origin Q x ∧ z=e)
```

### [sx_graph](SymmetryTrackEdges.lean#L39)

Theorem

```lean
theorem sx_graph (sym : ∀ x y, Q x y → Q y x) (ho : Origin Q o)
    (ne : ¬ Origin Q e) : Equivalent Q (Links (sx_edges Q e o))
```

### [sx_keep](SymmetryTrackEdges.lean#L59)

Theorem

```lean
theorem sx_keep (s : Equivalent Q (Links (sx_edges Q e o)))
    (d : Coupled (sx_edges Q e o) D) : Transport (sx_edges Q e o) D
```

### [sx_rows](SymmetryTrackEdges.lean#L55)

Theorem

```lean
theorem sx_rows (edge : Q x y ↔ Q u v) (zero : Origin Q x ↔ Origin Q u) (z : X) :
    sx_edges Q e o x y z ↔ sx_edges Q e o u v z
```

### [sx_shift_pair](SymmetryTrackEdges.lean#L66)

Theorem

```lean
theorem sx_shift_pair (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : rl_pair (Links (sx_edges Q e o)) M N) :
    LinkedPair (sx_edges Q e o) M N
```

### [sx_vertex](SymmetryTrackEdges.lean#L52)

Theorem

```lean
theorem sx_vertex (ho : Origin Q o) : ConstantRow (sx_edges Q e o) o e
```

## SymmetryTrackFrame

### [sx_address](SymmetryTrackFrame.lean#L38)

Theorem

```lean
theorem sx_address (r : Radial L e a) (h : Same L e x a) : Address K e x
```

### [sx_axis](SymmetryTrackFrame.lean#L80)

Theorem

```lean
theorem sx_axis (s : Equivalent Q (Links (sx_edges Q e o)))
    (zero : Origin Q o) (ne : ¬ Origin Q e) (one : rl_once Q e o) :
    AxisOrbit (sx_edges Q e o) e o
```

### [sx_distinguish](SymmetryTrackFrame.lean#L50)

Theorem

```lean
theorem sx_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : RawOrient K e) (det : Detects L e f) :
    rl_detect L e f
```

### [sx_frame](SymmetryTrackFrame.lean#L62)

Theorem

```lean
theorem sx_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : RawOrient K e) (det : Detects L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o
```

### [sx_orient](SymmetryTrackFrame.lean#L44)

Theorem

```lean
theorem sx_orient
    (turn : ∀ x, ∃ y D, ProbeSymmetry L D ∧ D x y ∧ Aligned L e y) : RawOrient K e
```

## SymmetryTrackRecover

### [sx_base](SymmetryTrackRecover.lean#L36)

Definition

```lean
def sx_base (Q : X → X → Prop) (e f o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧
  (∃ M a, Slide Q f M ∧ M a o ∧ M o e ∧ Q a e) ∧
  (∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  Detects Q e f
```

### [sx_coordinates](SymmetryTrackRecover.lean#L52)

Theorem

```lean
theorem sx_coordinates (b : sx_base Q e f o) (one : rl_once Q e o) :
    ∃ i, Spine Q e i o ∧ Anchor Q e ∧ Abelian Q e i ∧
      (∀ x y, Same Q f x y ↔ Same Q i x y)
```

### [sx_of_start](SymmetryTrackRecover.lean#L43)

Theorem

```lean
theorem sx_of_start (st : Start Q e f o) : sx_base Q e f o ∧ rl_once Q e o
```

### [sx_start](SymmetryTrackRecover.lean#L85)

Theorem

```lean
theorem sx_start (b : sx_base Q e f o) (one : rl_once Q e o) :
    ∃ i, Start Q e i o ∧ ∀ x y, Same Q f x y ↔ Same Q i x y
```

## SymmetryTrackReach

### [sx_contact](SymmetryTrackReach.lean#L53)

Theorem

```lean
theorem sx_contact (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (ao : M a o) (ae : L a e)
    (reach : sx_reach L e f) : ∃ t, Partner K e t ∧ L e t
```

### [sx_other](SymmetryTrackReach.lean#L41)

Theorem

```lean
theorem sx_other (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (al : Aligned L f x) :
    Same L e o x
```

### [sx_project](SymmetryTrackReach.lean#L74)

Theorem

```lean
theorem sx_project (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (pt : Partner K e t) (et : L e t)
    (reach : sx_reach L e f) (x : X) : ∃ a, Radial L e a ∧ Same L e x a
```

### [sx_reach](SymmetryTrackReach.lean#L38)

Definition

```lean
def sx_reach (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Aligned Q f x
```

### [sx_same_contact](SymmetryTrackReach.lean#L66)

Theorem

```lean
theorem sx_same_contact (ho : Origin L o) (ax : AxisOrbit K e o)
    (rx : Radial L e t) (tx : L x t) (ta : L a t) : Same L e x a
```

## SymmetryTrackDetect

### [sx_detect](SymmetryTrackDetect.lean#L44)

Theorem

```lean
theorem sx_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : RawOrient K e) (reach : sx_reach L e f) : Detects L e f
```

### [sx_hits](SymmetryTrackDetect.lean#L38)

Theorem

```lean
theorem sx_hits (pt : Partner K e t) (et : L e t) (px : Partner K e x) :
    ∃ u, Partner K e u ∧ L x u
```

### [sx_reach_of](SymmetryTrackDetect.lean#L71)

Theorem

```lean
theorem sx_reach_of (st : Start Q e f o) : sx_reach Q e f
```

## SymmetryTrackReduce

### [sx_position](SymmetryTrackReduce.lean#L38)

Theorem

```lean
theorem sx_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e
```

### [sx_reach_move](SymmetryTrackReduce.lean#L34)

Theorem

```lean
theorem sx_reach_move {R : X → X → Prop} (s : Equivalent Q R) (h : sx_reach Q e f) :
    sx_reach R e f := fun x => (h x).imp
  (fun ⟨t,r,k⟩ => ⟨t,(s.radial _ _).mp r,(s _ _).mp k⟩) (aligned_change s _ _).mp

theorem sx_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e
```

### [sx_reduce](SymmetryTrackReduce.lean#L45)

Theorem

```lean
theorem sx_reduce (sym : ∀ x y, Q x y → Q y x) (thin : Thin Q) (zero : Origin Q o)
    (step : ∃ M a, Slide Q f M ∧ M a o ∧ M o e ∧ Q a e)
    (turn : ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y)
    (reach : sx_reach Q e f) (one : rl_once Q e o) : sx_base Q e f o
```

## SymmetryTrackHidden

### [sx_free](SymmetryTrackHidden.lean#L38)

Definition

```lean
def sx_free (Q : X → X → Prop) (e : X) :=
  ∃ D x y, ProbeSymmetry Q D ∧ D e e ∧ D x y ∧ ¬ SameRow Q x y
```

### [sx_free_of](SymmetryTrackHidden.lean#L41)

Theorem

```lean
theorem sx_free_of (p : Spine Q e f o) : sx_free Q e
```

### [sx_hidden](SymmetryTrackHidden.lean#L61)

Theorem

```lean
theorem sx_hidden (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (m : Generation.Parallel L M) (oe : M o e)
    (free : sx_free L e) : ∃ f, ¬ Origin L f ∧ sx_quiet L e f
```

### [sx_pinned](SymmetryTrackHidden.lean#L49)

Theorem

```lean
theorem sx_pinned (ho : Origin L o) (ax : AxisOrbit K e o)
    (d : ProbeSymmetry L D) (ee : D e e) (xy : D x y) : Same L e x y
```

### [sx_quiet](SymmetryTrackHidden.lean#L35)

Definition

```lean
def sx_quiet (Q : X → X → Prop) (e x : X) :=
  ∀ t, Radial Q e t → ¬ Q x t
```

## SymmetryTrackFill

### [sx_fibre](SymmetryTrackFill.lean#L50)

Theorem

```lean
theorem sx_fibre (r : ReturnsAt K e f o) (s : Equivalent Q (Links K))
    (h : sx_quiet Q e x) (nx : ¬ Origin Q x) : Partner K f x
```

### [sx_fill](SymmetryTrackFill.lean#L36)

Definition

```lean
def sx_fill (Q : X → X → Prop) (e o : X) :=
  ∀ S : X → Prop, S o → (∃ x, sx_quiet Q e x ∧ ¬ Origin Q x ∧ S x) →
    (∀ M N, rl_pair Q M N → ∀ x y, S x → M x y → S y) →
    ∀ y, (∃ t, Radial Q e t ∧ Q y t) ∨ S y
```

### [sx_fill_of](SymmetryTrackFill.lean#L57)

Theorem

```lean
theorem sx_fill_of (st : Start Q e f o) : sx_fill Q e o
```

### [sx_pencil](SymmetryTrackFill.lean#L78)

Theorem

```lean
theorem sx_pencil (h : sx_fill Q e o) (free : sx_quiet Q e f) (live : ¬ Origin Q f)
    (ho : Origin Q o) : sx_reach Q e f
```

### [sx_residual](SymmetryTrackFill.lean#L47)

Theorem

```lean
theorem sx_residual (p : Spine Q e f o) (h : sx_quiet Q e x) : Aligned Q f x
```

### [sx_step](SymmetryTrackFill.lean#L43)

Definition

```lean
def sx_step (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ M o e ∧ Q a e ∧
    ∀ k, sx_quiet Q e k → ¬ Origin Q k → ∀ x y, M x y → Same Q k x y
```

### [sx_step_of](SymmetryTrackFill.lean#L69)

Theorem

```lean
theorem sx_step_of (st : Start Q e f o) : sx_step Q e o
```

## SymmetryTrackSite

### [sx_complete](SymmetryTrackSite.lean#L71)

Theorem

```lean
theorem sx_complete (h : sx_site Q e o) (one : rl_once Q e o)
    (nf : ¬ Origin Q f) (quiet : sx_quiet Q e f) : sx_base Q e f o
```

### [sx_find](SymmetryTrackSite.lean#L53)

Theorem

```lean
theorem sx_find (h : sx_site Q e o) (one : rl_once Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

### [sx_incidence](SymmetryTrackSite.lean#L45)

Theorem

```lean
theorem sx_incidence (h : sx_site Q e o) : Equivalent Q (Links (sx_edges Q e o))
```

### [sx_once](SymmetryTrackSite.lean#L49)

Theorem

```lean
theorem sx_once (h : sx_site Q e o) (rep : rl_round Q e o) : rl_once Q e o
```

### [sx_plain](SymmetryTrackSite.lean#L77)

Theorem

```lean
theorem sx_plain : sx_site Q e o ∧ rl_once Q e o ↔ ∃ i, Start Q e i o
```

### [sx_site](SymmetryTrackSite.lean#L36)

Definition

```lean
def sx_site (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sx_step Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧ sx_free Q e ∧ sx_fill Q e o
```

### [sx_site_of](SymmetryTrackSite.lean#L40)

Theorem

```lean
theorem sx_site_of (st : Start Q e f o) : sx_site Q e o
```

## SymmetryTrackCycle

### [sn_cycle](SymmetryTrackCycle.lean#L68)

Theorem

```lean
theorem sn_cycle (s : Start Q e f o) (x z : X) (nx : ¬ Origin Q x) :
    (∃ y, ¬ Origin Q y ∧ sx_quiet Q x y ∧ sx_quiet Q y z) ↔ Aligned Q x z
```

### [sn_move_quiet](SymmetryTrackCycle.lean#L35)

Theorem

```lean
theorem sn_move_quiet (g : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (h : sx_quiet Q x y) : sx_quiet Q u v
```

### [sn_resolve](SymmetryTrackCycle.lean#L44)

Theorem

```lean
theorem sn_resolve (s : Start Q e f o) (x y z : X)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (xy : sx_quiet Q x y) :
    (∃ t, Radial Q y t ∧ Q z t) ∨ Aligned Q x z
```

## SymmetryTrackLayer

### [sx_fold](SymmetryTrackLayer.lean#L47)

Theorem

```lean
theorem sx_fold (x : X)
    (two : ∀ z, sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z) : sx_return Q x
```

### [sx_layer](SymmetryTrackLayer.lean#L41)

Definition

```lean
def sx_layer (Q : X → X → Prop) (e : X) (S : X → Prop) :=
  ∀ P : (X → Prop) → Prop, P (sx_quiet Q e) → (∀ U, P U → P (sx_next Q U)) → P S
```

### [sx_live](SymmetryTrackLayer.lean#L64)

Theorem

```lean
theorem sx_live (ne : ¬ Origin Q e) (r : sx_return Q e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

### [sx_next](SymmetryTrackLayer.lean#L36)

Definition

```lean
def sx_next (Q : X → X → Prop) (S : X → Prop) (z : X) :=
  ∃ y, ¬ Origin Q y ∧ S y ∧ sx_quiet Q y z
```

### [sx_return](SymmetryTrackLayer.lean#L44)

Definition

```lean
def sx_return (Q : X → X → Prop) (e : X) :=
  ∃ S, sx_layer Q e S ∧ S e ∧ ∀ x, S x → Aligned Q e x
```

### [sx_reverse](SymmetryTrackLayer.lean#L52)

Theorem

```lean
theorem sx_reverse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (m : sx_step Q e o)
    (h : sx_quiet Q e f) (nf : ¬ Origin Q f) :
    sx_quiet Q f e ∧ ¬ Aligned Q e f
```

### [sx_shorten](SymmetryTrackLayer.lean#L73)

Theorem

```lean
theorem sx_shorten (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (m : sx_step Q e o) (r : sx_return Q e)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) (fz : sx_quiet Q f z) :
    Aligned Q e z
```

## SymmetryTrackGlobal

### [sx_aligned](SymmetryTrackGlobal.lean#L54)

Theorem

```lean
theorem sx_aligned (h : sx_env Q e o) (one : rl_once Q e o) (na : ¬ Origin Q a)
    (ea : Aligned Q e a) (z : X) : Aligned Q e z ↔ Aligned Q a z
```

### [sx_env](SymmetryTrackGlobal.lean#L37)

Definition

```lean
def sx_env (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sx_step Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
```

### [sx_env_of](SymmetryTrackGlobal.lean#L42)

Theorem

```lean
theorem sx_env_of (st : Start Q e f o) : sx_env Q e o
```

### [sx_global](SymmetryTrackGlobal.lean#L71)

Theorem

```lean
theorem sx_global (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e)
    (nx : ¬ Origin Q x) (v : sx_next Q (sx_quiet Q x) z) : Aligned Q x z
```

### [sx_mark](SymmetryTrackGlobal.lean#L50)

Theorem

```lean
theorem sx_mark (h : sx_env Q e o) : ¬ Origin Q e
```

## SymmetryTrackPeriod

### [sx_binary](SymmetryTrackPeriod.lean#L85)

Theorem

```lean
theorem sx_binary : sx_datum Q ↔ br_datum Q
```

### [sx_datum](SymmetryTrackPeriod.lean#L82)

Definition

```lean
def sx_datum (Q : X → X → Prop) :=
  ∃ e o, sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o
```

### [sx_fixed](SymmetryTrackPeriod.lean#L70)

Theorem

```lean
theorem sx_fixed :
    sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o ↔
      ∃ f, br_law Q e f o ∧ rl_round Q e o
```

### [sx_iff](SymmetryTrackPeriod.lean#L93)

Theorem

```lean
theorem sx_iff :
    sx_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A
```

### [sx_one_step](SymmetryTrackPeriod.lean#L60)

Theorem

```lean
theorem sx_one_step :
    sx_env Q e o ∧ sx_return Q e ∧ rl_once Q e o ↔ ∃ i, Start Q e i o
```

### [sx_period](SymmetryTrackPeriod.lean#L51)

Theorem

```lean
theorem sx_period (h : sx_env Q e o) (one : rl_once Q e o) :
    sx_return Q e ↔
      ∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z)
```

### [sx_recover](SymmetryTrackPeriod.lean#L34)

Theorem

```lean
theorem sx_recover (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e) :
    ∃ i, Start Q e i o
```

### [sx_return_of](SymmetryTrackPeriod.lean#L46)

Theorem

```lean
theorem sx_return_of (st : Start Q e f o) : sx_return Q e
```

### [sx_single](SymmetryTrackPeriod.lean#L66)

Theorem

```lean
theorem sx_single (h : sx_env Q e o) (rep : rl_round Q e o) : rl_once Q e o
```

## SymmetryTrackAlternation

### [sx_irreflexive](SymmetryTrackAlternation.lean#L42)

Theorem

```lean
theorem sx_irreflexive (p : Spine Q e f o) (nx : ¬ Origin Q x) : ¬ sx_quiet Q x x
```

### [sx_layers](SymmetryTrackAlternation.lean#L60)

Theorem

```lean
theorem sx_layers {S : X → Prop} (st : Start Q e f o) (nx : ¬ Origin Q x)
    (l : sx_layer Q x S) :
    (¬ S x ∧ ∀ z, S z ↔ sx_quiet Q x z) ∨ (S x ∧ ∀ z, S z ↔ Aligned Q x z)
```

### [sx_perp](SymmetryTrackAlternation.lean#L36)

Theorem

```lean
theorem sx_perp (p : Spine Q e f o) (nx : ¬ Origin Q x) :
    sx_quiet Q x y ↔ Projective.pairing Q e x y o
```

### [sx_same_ray](SymmetryTrackAlternation.lean#L45)

Theorem

```lean
theorem sx_same_ray (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : Aligned Q x y) (yz : sx_quiet Q y z) : sx_quiet Q x z
```

## SymmetryTrackRank

### [sx_obstruction](SymmetryTrackRank.lean#L37)

Theorem

```lean
theorem sx_obstruction (h : sx_env Q e o)
    (nf : ¬ Origin Q f) (nz : ¬ Origin Q z) (ef : sx_quiet Q e f)
    (fz : sx_quiet Q f z) (ez : sx_quiet Q e z) : ¬ sx_return Q e
```

### [sx_plane](SymmetryTrackRank.lean#L61)

Theorem

```lean
theorem sx_plane (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e) :
    ∃ f, Start Q e f o ∧ ¬ Origin Q f ∧ sx_quiet Q e f ∧
      (∀ x, ∃ a b, Grid Q e f a b x) ∧
      (∀ a b, Radial Q e a → Radial Q e b → ∃ x, Grid Q e f a b x) ∧
      (∀ a b c d x y, Grid Q e f a b x → Grid Q e f c d y →
        (SameRow Q x y ↔ a=c ∧ b=d)) ∧
      (∀ x, ¬ Origin Q x → ∃ y, ¬ Origin Q y ∧ Projective.pairing Q e x y o) ∧
      ∀ x y z, ¬ Origin Q x → ¬ Origin Q y → Projective.pairing Q e x y o →
        Projective.pairing Q e y z o → Projective.pairing Q e x z o → z=o
```

### [sx_rank](SymmetryTrackRank.lean#L45)

Theorem

```lean
theorem sx_rank (st : Start Q e f o) (nx : ¬ Origin Q x) :
    (∃ y, ¬ Origin Q y ∧ Projective.pairing Q e x y o) ∧
    ∀ y z, ¬ Origin Q y → Projective.pairing Q e x y o →
      Projective.pairing Q e y z o → Projective.pairing Q e x z o → z=o
```

## SymmetryTrackDual

### [sx_dual](SymmetryTrackDual.lean#L45)

Theorem

```lean
theorem sx_dual (st : Start Q e f o) :
    let A := Dual Q e true
    ReturnsAt A e f o ∧ Equivalent Q (Links A) ∧
    Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true)
```

### [sx_scale](SymmetryTrackDual.lean#L56)

Theorem

```lean
theorem sx_scale (st : Start Q e f o) :
    let A := Dual Q e true
    (∀ a b c, ReturnsAt A a b c → c=o ∧ a=e) ∧
    (∀ c, (∀ x y z, A x y z → ∃ w, Times (Links A) e f c z w ∧ A x y w) ↔ c=e) ∧
    ∃ t d, Plus (Links A) e f e e t ∧ A e e d ∧
      ∀ n : Nat, Power (Links A) e f t n d ↔ n=3
```

### [sx_solution](SymmetryTrackDual.lean#L67)

Theorem

```lean
theorem sx_solution (st : Start Q e f o) (rep : rl_round Q e o) :
    cl_datum (Dual Q e true)
```

### [sx_table](SymmetryTrackDual.lean#L36)

Theorem

```lean
theorem sx_table (st : Start Q e f o) : RealizesTable Q e f o (Dual Q e true)
```

## SymmetryTrackOperators

### [sx_consistent](SymmetryTrackOperators.lean#L36)

Theorem

```lean
theorem sx_consistent (r : ReturnsAt K e f o) (s : Equivalent Q (Links K)) :
    rl_round Q e o ↔ sx_datum Q
```

### [sx_operators](SymmetryTrackOperators.lean#L58)

Theorem

```lean
theorem sx_operators (st : Start Q e f o) (rep : rl_round Q e o) :
    let A := Dual Q e true
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ I, ordered_phase p I ∧ ordered_products p (ordered_scale p I) ∧
      (∀ d, ordered_products p d ↔ ∃ b,
        (polar_code_eq b I ∨ polar_code_eq b (polar_code_neg p I)) ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale p b v)) ∧
      ∀ a, ¬ ordered_eq2 a (polar_code_zero p,polar_code_zero p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := ((polar_code_one (Links A) e),polar_code_zero p,polar_code_zero p)
        (¬ polar_code_eq (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ polar_code_eq (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (polar_code_neg p (polar_code_one (Links A) e)) (B (B x)))) ∧
        ∀ x z,
          polar_code_eq (P (B x) z) (P x (B z)) ∧ polar_code_eq (P (C x) z) (polar_code_neg p (P x (C z))) ∧
          polar_code_eq (N (B x) z) (polar_code_neg p (N x (B z))) ∧ polar_code_eq (N (C x) z) (N x (C z))
```

### [sx_products](SymmetryTrackOperators.lean#L46)

Theorem

```lean
theorem sx_products (st : Start Q e f o) :
    let A := Dual Q e true
    let r := (sx_dual st).1
    rl_round Q e o ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w
```

## SymmetryTrackExamples

### [sx_real](SymmetryTrackExamples.lean#L37)

Theorem

```lean
theorem sx_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    sx_env (Links K) e o ∧ sx_return (Links K) e ∧ rl_once (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sx_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a
```

### [sx_skew](SymmetryTrackExamples.lean#L58)

Theorem

```lean
theorem sx_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    sx_env (Links K) e o ∧ sx_return (Links K) e ∧ rl_once (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sx_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w
```

## SymmetryTrackEntry

### [sx_exists](SymmetryTrackEntry.lean#L93)

Theorem

```lean
theorem sx_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      let A := Dual Q e true
      sx_datum Q ∧ sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o ∧
      Start Q e f o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      (∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z)) ∧
      (∀ n : Nat, fold_record A n (sx_datum Q)) ∧
      ∃ a, a≠e ∧ cl_datum (Dual Q a true) ∧ ¬ Agree A (Dual Q a true) ∧
        ∀ D, Transport A D ↔ Transport (Dual Q a true) D
```

### [sx_opposite](SymmetryTrackEntry.lean#L46)

Theorem

```lean
theorem sx_opposite (st : Start Q e f o) (rep : rl_round Q e o) :
    let A := Dual Q e true
    ∃ a b,
      let B := Dual Q a true
      IntrinsicSum Q a e o ∧ Q a e ∧ a≠e ∧ Start Q a b o ∧ rl_round Q a o ∧
      cl_datum B ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      ∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a A B
```

### [sx_record](SymmetryTrackEntry.lean#L66)

Theorem

```lean
theorem sx_record (n : Nat) :
    sx_datum Q ↔ ∃ e o,
      let A := Dual Q e true
      let R := fold_record A n
      R (sx_env Q e o) ∧ R (sx_return Q e) ∧ R (rl_round Q e o) ∧
      R (sx_datum Q) ∧
      R (sx_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ cl_datum K) ∧
      R (sx_env Q e o ∧ sx_return Q e ∧ rl_once Q e o ↔ ∃ i, Start Q e i o) ∧
      R (∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z)) ∧
      R (cl_datum A) ∧
      R (Agree (ReadQ A) (Projective.quadrance Q e true) ∧
        Agree (ReadS A) (Projective.spread Q e true)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P)
```

### [sx_symmetry](SymmetryTrackEntry.lean#L34)

Theorem

```lean
theorem sx_symmetry (st : Start Q e f o) (D : X → X → Prop) :
    Transport (Dual Q e true) D ↔ ProbeSymmetry Q D
```
