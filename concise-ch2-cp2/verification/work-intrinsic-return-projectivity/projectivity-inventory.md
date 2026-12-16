# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [projectivity-audit.json](projectivity-audit.json).

## ReturnProjectivityBase

### [pj_pair](ReturnProjectivityBase.lean#L40)

Definition

```lean
def pj_pair (Q M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v
```

### [pj_fixes](ReturnProjectivityBase.lean#L43)

Definition

```lean
def pj_fixes (Q M : X → X → Prop) (x : X) :=
  ∃ u, M x u ∧ Aligned Q x u
```

### [pj_three](ReturnProjectivityBase.lean#L47)

Definition

```lean
def pj_three (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → ∀ x y z,
    ¬ Origin Q x → ¬ Origin Q y → ¬ Origin Q z →
    ¬ Aligned Q x y → ¬ Aligned Q x z → ¬ Aligned Q y z →
    pj_fixes Q M x → pj_fixes Q M y → pj_fixes Q M z →
    ∀ w, pj_fixes Q M w
```

### [pj_one](ReturnProjectivityBase.lean#L55)

Definition

```lean
def pj_one (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → dr_invariant Q M
```

### [pj_read](ReturnProjectivityBase.lean#L58)

Theorem

```lean
theorem pj_read (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing Q e x y a) :
    Projective.pairing Q e u v a
```

## ReturnProjectivityLinear

### [pj_grid](ReturnProjectivityLinear.lean#L38)

Theorem

```lean
theorem pj_grid (p : Spine Q e f o) (g : Grid Q e f a b x) (row : SameRow Q x y) :
    Grid Q e f a b y
```

### [pj_add](ReturnProjectivityLinear.lean#L44)

Theorem

```lean
theorem pj_add (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (my : M y v) (mz : M z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w
```

### [pj_scale](ReturnProjectivityLinear.lean#L61)

Theorem

```lean
theorem pj_scale (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (my : M y v) (s : ProjectiveScale Q e a x y) :
    ProjectiveScale Q e a u v
```

### [pj_compose](ReturnProjectivityLinear.lean#L76)

Theorem

```lean
theorem pj_compose (p : Spine Q e f o) (xy : ProjectiveScale Q e a x y)
    (yz : ProjectiveScale Q e b y z) (ba : Times Q e f b a c) :
    ProjectiveScale Q e c x z
```

### [pj_distribute](ReturnProjectivityLinear.lean#L85)

Theorem

```lean
theorem pj_distribute (p : Spine Q e f o) (s : IntrinsicSum Q x y z)
    (a : ProjectiveScale Q e k x u) (b : ProjectiveScale Q e k y v)
    (c : ProjectiveScale Q e k z w) : IntrinsicSum Q u v w
```

## ReturnProjectivityComponents

### [pj_zero](ReturnProjectivityComponents.lean#L38)

Theorem

```lean
theorem pj_zero (p : Spine Q e f o) (ho : Origin Q a) (s : ProjectiveScale Q e a x u) :
    u=o
```

### [pj_row](ReturnProjectivityComponents.lean#L47)

Theorem

```lean
theorem pj_row (s : ProjectiveScale Q e a x u) (r : SameRow Q u v) :
    ProjectiveScale Q e a x v
```

### [pj_direction](ReturnProjectivityComponents.lean#L52)

Theorem

```lean
theorem pj_direction (s : ProjectiveScale Q e a x u) : Aligned Q x u
```

### [pj_same](ReturnProjectivityComponents.lean#L56)

Theorem

```lean
theorem pj_same (p : Spine Q e f o) (r : ProjectiveScale Q e c x u)
    (t : ProjectiveScale Q e c x v) : SameRow Q u v
```

### [pj_mixed](ReturnProjectivityComponents.lean#L66)

Theorem

```lean
theorem pj_mixed (p : Spine Q e f o) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (ax : ProjectiveScale Q e a x u) (byv : ProjectiveScale Q e b y v)
    (s : IntrinsicSum Q u v z) : ¬ Origin Q a ∧ ¬ Origin Q b
```

### [pj_component](ReturnProjectivityComponents.lean#L82)

Theorem

```lean
theorem pj_component (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (mx : M x i) (mu : M u j) (kx : ProjectiveScale Q e k x i)
    (ax : ProjectiveScale Q e a x u) : ProjectiveScale Q e k u j
```

### [pj_combine](ReturnProjectivityComponents.lean#L90)

Theorem

```lean
theorem pj_combine (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (mx : M x i) (my : M y j) (mz : M z w)
    (kx : ProjectiveScale Q e k x i) (ky : ProjectiveScale Q e k y j)
    (ax : ProjectiveScale Q e a x u) (byv : ProjectiveScale Q e b y v)
    (s : IntrinsicSum Q u v z) : ProjectiveScale Q e k z w
```

## ReturnProjectivitySpan

### [pj_annihilator](ReturnProjectivitySpan.lean#L40)

Theorem

```lean
theorem pj_annihilator (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    ∃ w, Projective.pairing Q e y w o ∧
      ∀ u, Projective.pairing Q e u w o → Aligned Q y u
```

### [pj_probe](ReturnProjectivitySpan.lean#L60)

Theorem

```lean
theorem pj_probe (p : Spine Q e f o) (ny : ¬ Origin Q y) (dif : ¬ Aligned Q x y) :
    ∃ w k, Projective.pairing Q e y w o ∧ Projective.pairing Q e x w k ∧
      ¬ Origin Q k ∧ ∀ u, Projective.pairing Q e u w o → Aligned Q y u
```

### [pj_span](ReturnProjectivitySpan.lean#L69)

Theorem

```lean
theorem pj_span (p : Spine Q e f o) (_nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (dif : ¬ Aligned Q x y) (z : X) :
    ∃ a b u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧
      IntrinsicSum Q u v z
```

### [pj_span_unique](ReturnProjectivitySpan.lean#L89)

Theorem

```lean
theorem pj_span_unique (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (dif : ¬ Aligned Q x y) (ax : ProjectiveScale Q e a x u)
    (byv : ProjectiveScale Q e b y v) (uv : IntrinsicSum Q u v z)
    (cx : ProjectiveScale Q e c x s) (dy : ProjectiveScale Q e d y t)
    (st : IntrinsicSum Q s t z) : a=c ∧ b=d
```

## ReturnProjectivityRight

### [pj_right_covers](ReturnProjectivityRight.lean#L38)

Theorem

```lean
theorem pj_right_covers (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    Covers (RightScale Q e f a)
```

### [pj_right_pair](ReturnProjectivityRight.lean#L57)

Theorem

```lean
theorem pj_right_pair (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, pj_pair Q (RightScale Q e f a) (RightScale Q e f b)
```

## ReturnProjectivityRightFrame

### [pj_right_live](ReturnProjectivityRightFrame.lean#L39)

Theorem

```lean
theorem pj_right_live (p : Spine Q e f o) (gx : Grid Q e f e b x) : ¬ Origin Q x
```

### [pj_right_all](ReturnProjectivityRightFrame.lean#L48)

Theorem

```lean
theorem pj_right_all (p : Spine Q e f o) (h : pj_three Q)
    (ra : Radial Q e a) (na : ¬ Origin Q a) : ∀ w, pj_fixes Q (RightScale Q e f a) w
```

### [pj_commutative](ReturnProjectivityRightFrame.lean#L72)

Theorem

```lean
theorem pj_commutative (p : Spine Q e f o) (h : pj_three Q) : Abelian Q e f
```

## ReturnProjectivityThree

### [pj_values](ReturnProjectivityThree.lean#L42)

Theorem

```lean
theorem pj_values (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : ¬ Aligned Q x y) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (mx : M x i) (my : M y j) (mz : M z w)
    (kx : ProjectiveScale Q e k x i) (ly : ProjectiveScale Q e l y j)
    (hz : ProjectiveScale Q e h z w) : k=h ∧ l=h
```

### [pj_scalar](ReturnProjectivityThree.lean#L67)

Theorem

```lean
theorem pj_scalar (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (nz : ¬ Origin Q z)
    (xy : ¬ Aligned Q x y) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (fx : pj_fixes Q M x) (fy : pj_fixes Q M y) (fz : pj_fixes Q M z) :
    ∃ k, ∀ u v, M u v → ProjectiveScale Q e k u v
```

### [pj_three_iff](ReturnProjectivityThree.lean#L84)

Theorem

```lean
theorem pj_three_iff (p : Spine Q e f o) : pj_three Q ↔ Abelian Q e f
```

## ReturnProjectivityBound

### [pj_bound](ReturnProjectivityBound.lean#L40)

Definition

```lean
def pj_bound (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → ∀ x y, ¬ Origin Q x → ¬ Origin Q y →
    ¬ Aligned Q x y → pj_fixes Q M x → pj_fixes Q M y →
    ∀ z, pj_fixes Q M z →
      Aligned Q x z ∨ Aligned Q y z ∨ ∀ w, pj_fixes Q M w
```

### [pj_bound_three](ReturnProjectivityBound.lean#L46)

Theorem

```lean
theorem pj_bound_three (h : pj_bound Q) : pj_three Q
```

### [pj_decide](ReturnProjectivityBound.lean#L50)

Theorem

```lean
theorem pj_decide (p : Spine Q e f o) (nx : ¬ Origin Q x) (z : X) :
    Aligned Q x z ∨ ¬ Aligned Q x z
```

### [pj_bound_iff](ReturnProjectivityBound.lean#L61)

Theorem

```lean
theorem pj_bound_iff (p : Spine Q e f o) : pj_bound Q ↔ Abelian Q e f
```

### [pj_carry](ReturnProjectivityBound.lean#L72)

Theorem

```lean
theorem pj_carry (m : pj_pair Q M N) (mx : M x u) (fix : pj_fixes Q M x) :
    Aligned Q x u
```

## ReturnProjectivityQuiet

### [pj_quiet](ReturnProjectivityQuiet.lean#L40)

Theorem

```lean
theorem pj_quiet (g : sc_base Q e o) (lb : Q b e) (lu : Q u e) (apart : ¬ Aligned Q b u) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

## ReturnProjectivityFrame

### [pj_axis](ReturnProjectivityFrame.lean#L41)

Definition

```lean
def pj_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [pj_support](ReturnProjectivityFrame.lean#L48)

Definition

```lean
def pj_support (Q : X → X → Prop) (e : X) :=
  ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧
    (∀ x, sx_quiet Q e x → pj_fixes Q M x) ∧
    ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬ Aligned Q b u
```

### [pj_axis_of](ReturnProjectivityFrame.lean#L53)

Theorem

```lean
theorem pj_axis_of (st : Start Q e f o) : pj_axis Q e o
```

### [pj_axes](ReturnProjectivityFrame.lean#L59)

Theorem

```lean
theorem pj_axes (g : sc_base Q e o) (h : pj_axis Q e o) :
    AxisOrbit (sx_edges Q e o) e o
```

### [pj_transverse](ReturnProjectivityFrame.lean#L73)

Theorem

```lean
theorem pj_transverse (g : sc_base Q e o) (ax : pj_axis Q e o)
    (supp : pj_support Q e) (bound : pj_bound Q) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f ∧ ∀ x, sx_quiet Q e x → Aligned Q f x
```

## ReturnProjectivityMirror

### [pj_mirror_quiet](ReturnProjectivityMirror.lean#L40)

Theorem

```lean
theorem pj_mirror_quiet (p : Spine Q e f o) (pair : pj_pair Q M N)
    (ee : N e e) (x : X) (quiet : sx_quiet Q e x) : pj_fixes Q M x
```

### [pj_mirror_moves](ReturnProjectivityMirror.lean#L61)

Theorem

```lean
theorem pj_mirror_moves (p : Spine Q e f o) (pair : pj_pair Q M N)
    (fz : M f z) (turn : HalfTurn Q f z) (gb : Grid Q e f a e b) (bu : N b u) :
    ¬ SameRow Q b u
```

### [pj_mirror](ReturnProjectivityMirror.lean#L76)

Theorem

```lean
theorem pj_mirror (p : Spine Q e f o) (anc : Anchor Q e) :
    ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧
      (∀ x, sx_quiet Q e x → pj_fixes Q M x) ∧
      ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬ Aligned Q b u
```

## ReturnProjectivityReconstruct

### [pj_base](ReturnProjectivityReconstruct.lean#L41)

Definition

```lean
def pj_base (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ pj_support Q e
```

### [pj_plane](ReturnProjectivityReconstruct.lean#L46)

Theorem

```lean
theorem pj_plane (base : pj_base Q e o) (bound : pj_bound Q) :
    ∃ i, Spine Q e i o ∧ Anchor Q e
```

### [pj_start](ReturnProjectivityReconstruct.lean#L60)

Theorem

```lean
theorem pj_start : pj_base Q e o ∧ pj_bound Q ↔ ∃ f, Start Q e f o
```

### [pj_cell](ReturnProjectivityReconstruct.lean#L72)

Theorem

```lean
theorem pj_cell : pj_base Q e o ∧ pj_bound Q ↔ ∃ K, fj_cell Q e o K
```

### [pj_angle](ReturnProjectivityReconstruct.lean#L75)

Theorem

```lean
theorem pj_angle (base : pj_base Q e o) (bound : pj_bound Q) :
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    sc_read Q e o (fun M => M)
```

## ReturnProjectivityPolar

### [pj_polar_same](ReturnProjectivityPolar.lean#L40)

Theorem

```lean
theorem pj_polar_same (du : Partners K L e f o) (nk : ¬ Origin (Links K) k) (x y : X) :
    Same (Links K) k x y ↔ Same (Links L) k x y
```

### [pj_polar_dilation](ReturnProjectivityPolar.lean#L55)

Theorem

```lean
theorem pj_polar_dilation (du : Partners K L e f o) :
    Dilation (Links K) D ↔ Dilation (Links L) D
```

### [pj_polar_probes](ReturnProjectivityPolar.lean#L73)

Theorem

```lean
theorem pj_polar_probes (du : Partners K L e f o) (x y u v : X) :
    SameProbes (Links K) x y u v ↔ SameProbes (Links L) x y u v
```

### [pj_polar](ReturnProjectivityPolar.lean#L90)

Theorem

```lean
theorem pj_polar (du : Partners K L e f o) : pj_pair (Links K) M N ↔ pj_pair (Links L) M N
```

### [pj_polar_aligned](ReturnProjectivityPolar.lean#L94)

Theorem

```lean
theorem pj_polar_aligned (du : Partners K L e f o) (x y : X) :
    Aligned (Links K) x y ↔ Aligned (Links L) x y
```

### [pj_polar_fixes](ReturnProjectivityPolar.lean#L98)

Theorem

```lean
theorem pj_polar_fixes (du : Partners K L e f o) (M : X → X → Prop) (x : X) :
    pj_fixes (Links K) M x ↔ pj_fixes (Links L) M x
```

### [pj_polar_tests](ReturnProjectivityPolar.lean#L102)

Theorem

```lean
theorem pj_polar_tests (du : Partners K L e f o) :
    (pj_three (Links K) ↔ pj_three (Links L)) ∧ (pj_one (Links K) ↔ pj_one (Links L))
```

## ReturnProjectivityEquiv

### [pj_pair_change](ReturnProjectivityEquiv.lean#L39)

Theorem

```lean
theorem pj_pair_change (s : Equivalent Q (Links K)) :
    pj_pair Q M N ↔ pj_pair (Links K) M N
```

### [pj_fixes_change](ReturnProjectivityEquiv.lean#L44)

Theorem

```lean
theorem pj_fixes_change (s : Equivalent Q (Links K)) (M : X → X → Prop) (x : X) :
    pj_fixes Q M x ↔ pj_fixes (Links K) M x
```

### [pj_three_change](ReturnProjectivityEquiv.lean#L48)

Theorem

```lean
theorem pj_three_change (s : Equivalent Q (Links K)) : pj_three Q ↔ pj_three (Links K)
```

### [pj_one_change](ReturnProjectivityEquiv.lean#L62)

Theorem

```lean
theorem pj_one_change (s : Equivalent Q (Links K)) : pj_one Q ↔ pj_one (Links K)
```

### [pj_kernel_pair](ReturnProjectivityEquiv.lean#L69)

Theorem

```lean
theorem pj_kernel_pair (r : ReturnsAt K e f o) :
    pj_pair (Links K) M N ↔ dr_pair K M N
```

### [pj_kernel_one](ReturnProjectivityEquiv.lean#L90)

Theorem

```lean
theorem pj_kernel_one (r : ReturnsAt K e f o) : pj_one (Links K) ↔ dr_spectral K
```

## ReturnProjectivityTrial

### [pj_trial](ReturnProjectivityTrial.lean#L41)

Definition

```lean
def pj_trial (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  (∃ x y, Q x y) ∧
  (∃ f, Trial (kp_seed Q e o) e f o ∧ K=fj_eval Q e f o) ∧
  Equivalent Q (Links K)
```

### [pj_extend](ReturnProjectivityTrial.lean#L46)

Theorem

```lean
theorem pj_extend (h : pj_trial Q e o K) : kp_answer Q e o K
```

### [pj_recognize](ReturnProjectivityTrial.lean#L51)

Theorem

```lean
theorem pj_recognize (h : kp_answer Q e o K) (three : pj_three Q) :
    dg_base Q e o
```

### [pj_cell_iff](ReturnProjectivityTrial.lean#L63)

Theorem

```lean
theorem pj_cell_iff : fj_cell Q e o K ↔ pj_trial Q e o K ∧ pj_three Q
```

### [pj_motion](ReturnProjectivityTrial.lean#L73)

Theorem

```lean
theorem pj_motion (h : fj_cell Q e o K) :
    (pj_one Q ↔ dr_spectral K) ∧ (pj_one Q ↔ fj_datum Q) ∧
    (pj_one Q ↔ fj_twice Q e o) ∧ (pj_one Q ↔ cl_full K)
```

### [pj_accept](ReturnProjectivityTrial.lean#L81)

Theorem

```lean
theorem pj_accept : po_keep Q e o K ↔ pj_trial Q e o K ∧ pj_three Q ∧ pj_one Q
```

## ReturnProjectivityLaw

### [pj_law](ReturnProjectivityLaw.lean#L41)

Definition

```lean
def pj_law (Q : X → X → Prop) (e o : X) :=
  pj_base Q e o ∧ pj_bound Q ∧ pj_one Q
```

### [pj_solution](ReturnProjectivityLaw.lean#L44)

Theorem

```lean
theorem pj_solution : pj_law Q e o ↔ ∃ K, po_keep Q e o K
```

### [pj_return](ReturnProjectivityLaw.lean#L54)

Theorem

```lean
theorem pj_return : pj_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M
```

### [pj_unmarked](ReturnProjectivityLaw.lean#L57)

Theorem

```lean
theorem pj_unmarked : (∃ e o, pj_law Q e o) ↔ Thin Q ∧ uf_datum Q
```

### [pj_formulas](ReturnProjectivityLaw.lean#L68)

Theorem

```lean
theorem pj_formulas (g : pj_base Q e o) (b : pj_bound Q) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Equivalent Q (Links K) ∧ WholeComparison K ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false)
```

### [pj_select](ReturnProjectivityLaw.lean#L82)

Theorem

```lean
theorem pj_select (h : pj_law Q e o) :
    uf_reply Q e o K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [pj_growth](ReturnProjectivityLaw.lean#L89)

Theorem

```lean
theorem pj_growth (h : pj_law Q e o) (r : FullReply (kp_seed Q e o) K) :
    po_keep Q e o K ∧ dr_law K ∧
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
    (∀ M N, pj_pair Q M N ↔ dr_pair K M N) ∧
    (∀ M N, pj_pair Q M N ↔ dr_pair (sh_table K) M N)
```

## ReturnProjectivityFixed

### [pj_datum](ReturnProjectivityFixed.lean#L41)

Definition

```lean
def pj_datum (Q : X → X → Prop) :=
  ∃ e, DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ pj_law R E O
```

### [pj_exist](ReturnProjectivityFixed.lean#L46)

Theorem

```lean
theorem pj_exist : pj_datum Q ↔ ∃ e K L, po_observe Q e K L
```

### [pj_equiv](ReturnProjectivityFixed.lean#L56)

Theorem

```lean
theorem pj_equiv : pj_datum Q ↔ fj_datum Q
```

### [pj_selection](ReturnProjectivityFixed.lean#L59)

Theorem

```lean
theorem pj_selection (q : pj_datum Q) :
    po_observe Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [pj_again](ReturnProjectivityFixed.lean#L64)

Theorem

```lean
theorem pj_again (h : po_observe Q e K L) :
    pj_datum Q ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
    po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

### [pj_record](ReturnProjectivityFixed.lean#L73)

Theorem

```lean
theorem pj_record (h : po_observe Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (pj_datum Q ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
       po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∀ (Y : Type) (R : Y → Y → Prop), pj_datum R ↔ ∃ a A B, po_observe R a A B) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j k : Y),
         Spine R i j k → (pj_three R ↔ Abelian R i j)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnProjectivityDegree

### [pj_degree](ReturnProjectivityDegree.lean#L41)

Theorem

```lean
theorem pj_degree (base : pj_base Q e o) (bound : pj_bound Q)
    (rep : FullReply (kp_seed Q e o) K) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ sh_table K a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3)
```

## ReturnProjectivityExamples

### [pj_readback](ReturnProjectivityExamples.lean#L41)

Theorem

```lean
theorem pj_readback (r : ReturnsAt K e f o) :
    pj_base (Links K) e o ∧ pj_bound (Links K) ∧
    (pj_law (Links K) e o ↔ cl_full K) ∧
    (pj_one (Links (sh_table K)) ↔ cl_full K)
```

### [pj_closed](ReturnProjectivityExamples.lean#L54)

Theorem

```lean
theorem pj_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop),
      pj_law (Links K) e o ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
      po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
      Agree K (Dual (Links K) e true) ∧ Agree L (Dual (Links K) e false) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)))
```

### [pj_real_closed](ReturnProjectivityExamples.lean#L73)

Theorem

```lean
theorem pj_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      pj_base (Links K) e o ∧ pj_bound (Links K) ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      pj_pair (Links K) M M ∧ ¬ dr_invariant (Links K) M ∧ ¬ pj_one (Links K)
```

### [pj_gap_closed](ReturnProjectivityExamples.lean#L85)

Theorem

```lean
theorem pj_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      pj_base (Links K) e o ∧ pj_bound (Links K) ∧ Partners K L e f o ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ pj_one (Links K) ∧ ¬ pj_one (Links L)
```
