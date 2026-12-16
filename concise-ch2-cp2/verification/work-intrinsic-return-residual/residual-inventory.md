# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [residual-audit.json](residual-audit.json).

## ReturnResidualOpposite

### [rs_minus](ReturnResidualOpposite.lean#L35)

Theorem

```lean
theorem rs_minus (p : Spine Q e f o) (neg : Plus Q e f e a o) : ScalarCentre Q e f a
```

### [rs_sandwich](ReturnResidualOpposite.lean#L46)

Theorem

```lean
theorem rs_sandwich (p : Spine Q e f o) (a : Adjoint Q e f i j)
    (sq : SquareValue Q e f b) (ib : Times Q e f i b u) (uj : Times Q e f u j v) :
    SquareValue Q e f v
```

### [rs_square_block](ReturnResidualOpposite.lean#L56)

Theorem

```lean
theorem rs_square_block (p : Spine Q e f o) (a : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (sq : SquareValue Q e f b) (nb : ¬ Origin Q b)
    (ib : Times Q e f i b u) (bj : Times Q e f b j u) : False
```

## ReturnResidualPhase

### [rs_reverse_unit](ReturnResidualPhase.lean#L35)

Theorem

```lean
theorem rs_reverse_unit (p : Spine Q e f o) (unit : Times Q e f x y e) :
    Times Q e f y x e
```

### [rs_product_unit](ReturnResidualPhase.lean#L42)

Theorem

```lean
theorem rs_product_unit (p : Spine Q e f o) (ux : UnitFactor Q e f x)
    (uy : UnitFactor Q e f y) (xy : Times Q e f x y z) : UnitFactor Q e f z
```

### [rs_norm_unit](ReturnResidualPhase.lean#L52)

Theorem

```lean
theorem rs_norm_unit (p : Spine Q e f o) (sq : SquareValue Q e f b)
    (ub : UnitFactor Q e f b) : b=e
```

### [rs_unit_halves](ReturnResidualPhase.lean#L67)

Theorem

```lean
theorem rs_unit_halves (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∀ a, UnitFactor Q e f a →
      ∃ d u, Adjoint Q e f d u ∧ Times Q e f d u e ∧ Times Q e f u a d
```

### [rs_phase_unanchored](ReturnResidualPhase.lean#L85)

Theorem

```lean
theorem rs_phase_unanchored (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∃ i, AxialPhase Q e f o i
```

### [rs_phase](ReturnResidualPhase.lean#L91)

Theorem

```lean
theorem rs_phase (p : Spine Q e f o) (_anc : Anchor Q e)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∃ i, AxialPhase Q e f o i
```

## ReturnResidualAdjoint

### [rs_swap_contact](ReturnResidualAdjoint.lean#L36)

Theorem

```lean
theorem rs_swap_contact (p : Spine Q e f o) (anc : Anchor Q e)
    (xy : Times Q e f x y u) (yx : Times Q e f y x v) (hit : Q e u) : Q e v
```

### [rs_adjoint](ReturnResidualAdjoint.lean#L48)

Theorem

```lean
theorem rs_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (m : sc_pair Q M N)
    (ea : M e a) (be : N b e) : Adjoint Q e f a b
```

## ReturnResidualBlock

### [rs_square_commute](ReturnResidualBlock.lean#L35)

Theorem

```lean
theorem rs_square_commute (p : Spine Q e f o) (sym : CommutesAt Q e f i d)
    (dd : Times Q e f d d c) : CommutesAt Q e f i c
```

### [rs_block](ReturnResidualBlock.lean#L43)

Theorem

```lean
theorem rs_block (p : Spine Q e f o) (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (a : Adjoint Q e f i j) (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (unit : ∀ {d}, UnitFactor Q e f d → CommutesAt Q e f i d)
    (iy : Times Q e f i y u) (yj : Times Q e f y j u) : Origin Q y
```

### [rs_centre](ReturnResidualBlock.lean#L63)

Theorem

```lean
theorem rs_centre (p : Spine Q e f o) (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (phase : AxialPhase Q e f o i)
    (unit : ∀ {d}, UnitFactor Q e f d → CommutesAt Q e f i d) :
    ScalarCentre Q e f i
```

## ReturnResidualRing

### [rs_abelian](ReturnResidualRing.lean#L38)

Theorem

```lean
theorem rs_abelian (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (unit : ∀ {a b}, UnitFactor Q e f a → UnitFactor Q e f b → CommutesAt Q e f a b) : Abelian Q e f
```

## ReturnResidualScalar

### [rs_norm](ReturnResidualScalar.lean#L36)

Theorem

```lean
theorem rs_norm (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q M N) (ez : M e z) (bz : N b z) : SquareValue Q e f b
```

### [rs_unit](ReturnResidualScalar.lean#L43)

Theorem

```lean
theorem rs_unit (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q D D) (ed : D e d) : UnitFactor Q e f d
```

### [rs_read](ReturnResidualScalar.lean#L51)

Theorem

```lean
theorem rs_read (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q M N) (g : sc_pair Q D D)
    (ez : M e z) (bz : N b z) (bt : D b t) (ta : D t a) :
    SquareValue Q e f b ∧ ∃ d c,
      UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a
```

## ReturnResidualPath

### [rs_paths](ReturnResidualPath.lean#L36)

Definition

```lean
def rs_paths (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D S W z b, sc_pair Q U V ∧ sc_pair Q D D ∧ sc_run Q e S W ∧
      U e z ∧ V b z ∧ W D b a ∧ S a ∧ (∀ x, S x → Radial Q a x)
```

### [rs_target](ReturnResidualPath.lean#L42)

Theorem

```lean
theorem rs_target (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (h : rs_paths Q e o) (r : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧
      ∀ b, SameRow Q a b → b=a
```

### [rs_first](ReturnResidualPath.lean#L57)

Theorem

```lean
theorem rs_first (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (neq : e≠o)
    (h : rs_paths Q e o) : ct_axis Q e o
```

### [rs_forget](ReturnResidualPath.lean#L63)

Theorem

```lean
theorem rs_forget (h : ct_paths Q e o) : rs_paths Q e o
```

### [rs_halves](ReturnResidualPath.lean#L71)

Theorem

```lean
theorem rs_halves (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (step : sx_step Q e o) (h : rs_paths Q e o)
    (ra : Radial Q e a) : a=o ∨
      ∃ U V D z b t, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b t ∧ D t a
```

## ReturnResidualOrbit

### [rs_orbit](ReturnResidualOrbit.lean#L34)

Theorem

```lean
theorem rs_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [rs_names](ReturnResidualOrbit.lean#L44)

Theorem

```lean
theorem rs_names (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : DistinctAxis Q e
```

### [rs_orbit_map](ReturnResidualOrbit.lean#L57)

Theorem

```lean
theorem rs_orbit_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (h : ct_axis Q e o) :
    ct_axis R E O
```

## ReturnResidualStationary

### [rs_image](ReturnResidualStationary.lean#L35)

Theorem

```lean
theorem rs_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (off : sx_quiet Q e o)
    (d : Bridge Q Q D) (oy : D o y) (ey : Aligned Q e y) : y=o
```

### [rs_exception](ReturnResidualStationary.lean#L52)

Theorem

```lean
theorem rs_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o
```

### [rs_stationary](ReturnResidualStationary.lean#L68)

Theorem

```lean
theorem rs_stationary (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (fixed : rb_still Q e)
    (d : Bridge Q Q D) : sc_turn Q D
```

## ReturnResidualOrigin

### [rs_origin](ReturnResidualOrigin.lean#L37)

Theorem

```lean
theorem rs_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o
```

### [rs_zero](ReturnResidualOrigin.lean#L61)

Theorem

```lean
theorem rs_zero (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o) : Origin Q o
```

## ReturnResidualFaithful

### [rs_faithful](ReturnResidualFaithful.lean#L38)

Theorem

```lean
theorem rs_faithful (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P T) (nx : ¬ Origin Q x)
    (xa : M x a) (xb : P x b) (row : SameRow Q a b)
    (yu : M y u) (yv : P y v) : SameRow Q u v
```

### [rs_edge](ReturnResidualFaithful.lean#L59)

Definition

```lean
def rs_edge (Q M N D : X → X → Prop) :=
  ∃ x y z w, Q x y ∧ Chain M D x z ∧ Chain D N y w ∧ Q z w
```

### [rs_test](ReturnResidualFaithful.lean#L63)

Definition

```lean
def rs_test (Q : X → X → Prop) :=
  ∀ M D, sc_pair Q M M → sc_pair Q D D → rs_edge Q M M D
```

## ReturnResidualNatural

### [rs_natural](ReturnResidualNatural.lean#L35)

Definition

```lean
def rs_natural (Q D M : X → X → Prop) :=
  ∀ {x y u v t}, D x u → M x y → D y t → M u v → SameRow Q t v
```

### [rs_observe](ReturnResidualNatural.lean#L38)

Theorem

```lean
theorem rs_observe (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (d : Bridge Q Q D) (m : sc_pair Q M N) (c : rs_edge Q M N D) :
    rs_natural Q D M
```

### [rs_compose](ReturnResidualNatural.lean#L54)

Theorem

```lean
theorem rs_compose {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (a : rs_natural Q D M) (b : rs_natural Q D P) :
    rs_natural Q D (Chain M P)
```

### [rs_transfer](ReturnResidualNatural.lean#L64)

Theorem

```lean
theorem rs_transfer {P T : X → X → Prop} (d : Bridge Q Q D)
    (p : sc_pair Q P T) (h : ∀ {x y z}, M x y → P x z → SameRow Q y z)
    (r : rs_natural Q D P) : rs_natural Q D M
```

### [rs_positive](ReturnResidualNatural.lean#L76)

Theorem

```lean
theorem rs_positive (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    sc_pair Q (Chain M (Reverse N)) (Reverse (Chain M (Reverse N)))
```

## ReturnResidualTurn

### [rs_turn](ReturnResidualTurn.lean#L36)

Definition

```lean
def rs_turn (Q D : X → X → Prop) :=
  (∀ M, sc_pair Q M M → rs_edge Q M M D) ∧
  (∀ M, sc_pair Q M (Reverse M) → rs_edge Q M (Reverse M) D)
```

### [rs_all](ReturnResidualTurn.lean#L40)

Theorem

```lean
theorem rs_all (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : rs_paths Q e o) (d : Bridge Q Q D) (test : rs_turn Q D)
    (m : sc_pair Q M N) : rs_natural Q D M
```

### [rs_probes](ReturnResidualTurn.lean#L59)

Theorem

```lean
theorem rs_probes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : rs_paths Q e o) (d : Bridge Q Q D) (test : rs_turn Q D) : sc_turn Q D
```

## ReturnResidualCommute

### [rs_orders](ReturnResidualCommute.lean#L36)

Theorem

```lean
theorem rs_orders (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : rs_test Q) :
    ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z
```

### [rs_orders_map](ReturnResidualCommute.lean#L51)

Theorem

```lean
theorem rs_orders_map (d : Bridge Q R G)
    (orders : ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z) :
    ∀ M D, sc_pair R M M → sc_pair R D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow R y z
```

## ReturnResidualUnit

### [rs_common](ReturnResidualUnit.lean#L37)

Theorem

```lean
theorem rs_common (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (ua : UnitFactor Q e f a) : ∃ M, sc_pair Q M M ∧ M e a
```

### [rs_unit_commute](ReturnResidualUnit.lean#L61)

Theorem

```lean
theorem rs_unit_commute (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (comm : ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z)
    {a b : X} (ua : UnitFactor Q e f a) (ub : UnitFactor Q e f b) :
    CommutesAt Q e f a b
```

## ReturnResidualPlane

### [rs_plane](ReturnResidualPlane.lean#L34)

Theorem

```lean
theorem rs_plane (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (loc : ct_axis Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Spine R E F O ∧ Anchor R E
```

## ReturnResidualTwo

### [rs_two](ReturnResidualTwo.lean#L35)

Definition

```lean
def rs_two (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D z b t, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b t ∧ D t a
```

### [rs_two_map](ReturnResidualTwo.lean#L41)

Theorem

```lean
theorem rs_two_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (h : rs_two Q e o) : rs_two R E O
```

### [rs_polar](ReturnResidualTwo.lean#L54)

Theorem

```lean
theorem rs_polar (p : Spine Q e f o) (anc : Anchor Q e) (h : rs_two Q e o) :
    ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a
```

### [rs_sample](ReturnResidualTwo.lean#L64)

Theorem

```lean
theorem rs_sample (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (h : rs_two Q e o) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)
```

## ReturnResidualTest

### [rs_input](ReturnResidualTest.lean#L38)

Definition

```lean
def rs_input (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ rs_paths Q e o ∧
    rs_test Q ∧ ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ rs_turn Q D
```

### [rs_weaken](ReturnResidualTest.lean#L42)

Theorem

```lean
theorem rs_weaken (c : ge_cross Q e D D) (m : sc_pair Q M N) : rs_edge Q M N D
```

### [rs_cross](ReturnResidualTest.lean#L46)

Theorem

```lean
theorem rs_cross (g : ir_base Q e o) (c : sc_cycle Q e o) (m : sc_pair Q M N) :
    ge_cross Q e M N
```

### [rs_restrict](ReturnResidualTest.lean#L52)

Theorem

```lean
theorem rs_restrict (g : ir_base Q e o) (c : sc_cycle Q e o) :
    rs_input Q e o
```

## ReturnResidualMarked

### [rs_marked](ReturnResidualMarked.lean#L40)

Theorem

```lean
theorem rs_marked : rs_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [rs_contact](ReturnResidualMarked.lean#L71)

Theorem

```lean
theorem rs_contact : rs_input Q e o ↔ ct_input Q e o
```

### [rs_unrestricted](ReturnResidualMarked.lean#L74)

Theorem

```lean
theorem rs_unrestricted (h : rs_input Q e o) :
    ∀ M N, sc_pair Q M N → ge_cross Q e M N
```

### [rs_binary](ReturnResidualMarked.lean#L79)

Theorem

```lean
theorem rs_binary :
    (∃ e o, rs_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

## ReturnResidualMeeting

### [rs_corner](ReturnResidualMeeting.lean#L37)

Theorem

```lean
theorem rs_corner (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (d : sc_pair (Links K) D D)
    (xz : M x z) (bz : N b z) (bt : D b t) (ty : D t y)
    (zu : D z u) (uv : D u v) : Links K y x ↔ Links K v z
```

### [rs_meeting](ReturnResidualMeeting.lean#L50)

Theorem

```lean
theorem rs_meeting (r : ReturnsAt K e f o) :
    (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ↔ ct_pair r.spine
```

## ReturnResidualOperators

### [rs_operators](ReturnResidualOperators.lean#L36)

Theorem

```lean
theorem rs_operators (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (d : sc_pair (Links K) D D)
    (xz : M x z) (bz : N b z) (bt : D b t) (ty : D t y) (yx : Links K y x) :
    let p := r.spine
    let neg := polar_code_neg p
    let one := polar_code_one (Links K) e
    Projective.pairing (Links K) e z z e ∧
    ∃ I, ordered_phase p I ∧
      (∀ a b, D a b → ordered_geometry_action p I a b) ∧
      (∀ a b c d h, D a b → D b c → D c d → D d h → SameRow (Links K) a h) ∧
      ∀ v, let B := ordered_boost p v
           let C := ordered_compact p
           let S := fun x => B (B x)
           let A := fun x => C (ordered_scale p I v) (C v x)
           (∀ a, ordered_eq3 (A (S a)) (S (A a)) ∧
              ordered_eq3 (A (A a)) (ordered_act p (neg one) (S (S a)))) ∧
           ∀ sign : Bool, let H := cond sign (joint_positive p) (joint_negative p)
             ∀ a b, polar_code_eq (H (S a) b) (H a (S b)) ∧
               polar_code_eq (H (A a) b) (neg (H a (A b)))
```

## ReturnResidualBalance

### [rs_two_iff](ReturnResidualBalance.lean#L35)

Theorem

```lean
theorem rs_two_iff (st : Start Q e f o) : rs_two Q e o ↔ rs_input Q e o
```

### [rs_paths_iff](ReturnResidualBalance.lean#L52)

Theorem

```lean
theorem rs_paths_iff (st : Start Q e f o) : rs_paths Q e o ↔ rs_two Q e o
```

### [rs_balance](ReturnResidualBalance.lean#L57)

Theorem

```lean
theorem rs_balance (r : ReturnsAt K e f o) :
    rs_two (Links K) e o ↔ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ct_pair r.spine
```

### [rs_one_extra](ReturnResidualBalance.lean#L66)

Theorem

```lean
theorem rs_one_extra (r : ReturnsAt K e f o) :
    rs_two (Links K) e o ↔
      ex_sample (Links K) (fun D => sc_pair (Links K) D D) ∧
      (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x)
```

## ReturnResidualModels

### [rs_real](ReturnResidualModels.lean#L36)

Theorem

```lean
theorem rs_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let z := polar_code_zero p
      let v := (polar_code_one (Links K) e,z)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ s : Bool, ∃ A, (∀ x, ∃ a, A x a) ∧ ct_samples p A v s (!s) ∧
        ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s) ∧
      ¬ (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ∧ ¬ rs_two (Links K) e o
```

### [rs_gap](ReturnResidualModels.lean#L52)

Theorem

```lean
theorem rs_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (_r : ReturnsAt K e f o),
      (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ∧
      Expands K K ∧ History.Continues K e f o ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧ ¬ rs_two (Links K) e o
```

## ReturnResidualSolution

### [rs_solution](ReturnResidualSolution.lean#L37)

Theorem

```lean
theorem rs_solution (h : rs_input Q e o) :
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

### [rs_feedback](ReturnResidualSolution.lean#L54)

Theorem

```lean
theorem rs_feedback (h : rs_input Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ rs_input (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) ∧
    ∀ n, fold_record K n (rs_input Q e o ∧ (rs_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o) ∧
      rs_input (Links K) e o ∧ (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

### [rs_example](ReturnResidualSolution.lean#L68)

Theorem

```lean
theorem rs_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      rs_input Q e o ∧ Origin Q o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ rs_input (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ct_pair (sx_dual st).1.spine ∧ ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (rs_input Q e o ∧ (rs_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```
