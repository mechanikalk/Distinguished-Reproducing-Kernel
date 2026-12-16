# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [geo-audit.json](geo-audit.json).

## ReturnGeoSpread

### [ge_next](ReturnGeoSpread.lean#L41)

Theorem

```lean
theorem ge_next (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : N y v) (xy : Q x y) :
    SameRow Q y v
```

### [ge_off](ReturnGeoSpread.lean#L68)

Theorem

```lean
theorem ge_off (sym : ∀ x y, Q x y → Q y x)
    (live : ¬ Origin Q f) (quiet : sx_quiet Q e f) :
    ¬ ∀ y, Aligned Q e y
```

### [ge_pass](ReturnGeoSpread.lean#L46)

Theorem

```lean
theorem ge_pass (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : M y v)
    (share : ∃ t, Q x t ∧ Q y t) : SameRow Q y v
```

### [ge_spread](ReturnGeoSpread.lean#L54)

Theorem

```lean
theorem ge_spread (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yv : M y v) :
    SameRow Q y v ∨ ∀ x u, M x u → SameRow Q x u → Radial Q x y
```

### [ge_touch](ReturnGeoSpread.lean#L34)

Theorem

```lean
theorem ge_touch (al : Aligned Q x y) (xt : Q x t) (yt : Q y t) : SameRow Q x y
```

## ReturnGeoWalk

### [ge_aligned](ReturnGeoWalk.lean#L89)

Theorem

```lean
theorem ge_aligned (live : ¬ Origin Q e) (neq : e≠o) (loc : ge_axis Q e o)
    (al : Aligned Q e x) : Radial Q e x
```

### [ge_axis](ReturnGeoWalk.lean#L48)

Definition

```lean
def ge_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N S, sc_pair Q M N ∧ ge_cross Q e M N ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x
```

### [ge_cross](ReturnGeoWalk.lean#L36)

Definition

```lean
def ge_cross (Q : X → X → Prop) (e : X) (D T : X → X → Prop) :=
  ∀ M N, sc_pair Q M N → ∃ x y v w t,
    Q e x ∧ M e y ∧ D y v ∧ T x w ∧ N w t ∧ Q v t
```

### [ge_follow](ReturnGeoWalk.lean#L59)

Theorem

```lean
theorem ge_follow (p : sc_pair Q M N) (w : ge_walk Q e M S a) (b : X) :
    ∃ z, rb_walk Q e b M S a z
```

### [ge_quiet](ReturnGeoWalk.lean#L82)

Theorem

```lean
theorem ge_quiet (live : ¬ Origin Q e) (neq : e≠o) (loc : ge_axis Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

### [ge_target](ReturnGeoWalk.lean#L69)

Theorem

```lean
theorem ge_target (live : ¬ Origin Q e) (loc : ge_axis Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [ge_walk](ReturnGeoWalk.lean#L41)

Definition

```lean
def ge_walk (Q : X → X → Prop) (e : X) (M : X → X → Prop) (S : X → Prop) (a : X) :=
  ∀ P : (X → Prop) → X → Prop,
    (∀ x, M e x → P (sx_quiet Q e) x) →
    (∀ A x y, P A x → M x y → P (sx_next Q A) y) → P S a
```

### [ge_walk_of](ReturnGeoWalk.lean#L54)

Theorem

```lean
theorem ge_walk_of (w : rb_walk Q e b M S a z) : ge_walk Q e M S a
```

## ReturnGeoFaithful

### [ge_determined](ReturnGeoFaithful.lean#L73)

Theorem

```lean
theorem ge_determined {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z
```

### [ge_faithful](ReturnGeoFaithful.lean#L87)

Theorem

```lean
theorem ge_faithful {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ge_axis Q e o) (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z
```

### [ge_fixed_base](ReturnGeoFaithful.lean#L36)

Theorem

```lean
theorem ge_fixed_base (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N)
    (eu : M e u) (er : SameRow Q e u) (xz : M x z) : SameRow Q x z
```

### [ge_rows](ReturnGeoFaithful.lean#L62)

Theorem

```lean
theorem ge_rows (p : sc_pair Q M N) (xa : M x a) (yb : M y b) :
    SameRow Q x y ↔ SameRow Q a b
```

## ReturnGeoCross

### [ge_compare](ReturnGeoCross.lean#L40)

Theorem

```lean
theorem ge_compare (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D)
    (m : sc_pair Q M N) (xa : M x a) (xb : ir_push (Reverse D) M x b) :
    SameRow Q a b
```

### [ge_cross_of](ReturnGeoCross.lean#L74)

Theorem

```lean
theorem ge_cross_of (sym : ∀ x y, Q x y → Q y x)
    (hit : Q a e) (r : rb_turn Q D) : ge_cross Q e D D
```

### [ge_diag](ReturnGeoCross.lean#L66)

Theorem

```lean
theorem ge_diag (ea : Q e a) (r : rb_turn Q D) : ge_cross Q e D D
```

### [ge_same_direction](ReturnGeoCross.lean#L34)

Theorem

```lean
theorem ge_same_direction (m : sc_pair Q M N) {P R : X → X → Prop}
    (p : sc_pair Q P R) (ey : M e y) (ez : P e z) : Aligned Q y z
```

### [ge_turn](ReturnGeoCross.lean#L53)

Theorem

```lean
theorem ge_turn (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D) :
    sc_turn Q D
```

## ReturnGeoCommute

### [ge_commute](ReturnGeoCommute.lean#L38)

Theorem

```lean
theorem ge_commute (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (m : sc_pair Q M N)
    (cross : ge_cross Q e M N) (p : sc_pair Q U V)
    (xy : Chain U M x y) (xz : Chain M U x z) : SameRow Q y z
```

### [ge_saturate](ReturnGeoCommute.lean#L51)

Theorem

```lean
theorem ge_saturate (p : sc_pair Q U V) :
    ∃ P, sc_pair Q P V ∧ ∀ x y z, U x y → SameRow Q y z → P x z
```

## ReturnGeoLift

### [ge_joint](ReturnGeoLift.lean#L38)

Theorem

```lean
theorem ge_joint (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (m : sc_pair Q M N)
    (cross : ge_cross Q e M N) (p : sc_pair Q U V)
    (eb : U e b) (w : ge_walk Q e M S a) :
    ∃ z v, rb_walk Q e b M S a z ∧ U a v ∧ SameRow Q v z
```

### [ge_local](ReturnGeoLift.lean#L60)

Theorem

```lean
theorem ge_local (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) : rb_local Q e o
```

## ReturnGeoBack

### [ge_axis_of](ReturnGeoBack.lean#L83)

Theorem

```lean
theorem ge_axis_of (g : ir_base Q e o) (c : sc_cycle Q e o) : ge_axis Q e o
```

### [ge_pair_cross](ReturnGeoBack.lean#L60)

Theorem

```lean
theorem ge_pair_cross (ex : Q e x)
    (agree : ∀ {A B C D : X → X → Prop} {a b y z : X}, sc_pair Q A B → sc_pair Q C D →
      A e a → C e b → A b y → C a z → SameRow Q y z)
    (m : sc_pair Q M N) : ge_cross Q e M N
```

### [ge_preaxis](ReturnGeoBack.lean#L74)

Theorem

```lean
theorem ge_preaxis (ex : Q e x) (loc : rb_local Q e o)
    (agree : ∀ {A B C D : X → X → Prop} {a b y z : X}, sc_pair Q A B → sc_pair Q C D →
      A e a → C e b → A b y → C a z → SameRow Q y z) : ge_axis Q e o
```

### [ge_prior](ReturnGeoBack.lean#L39)

Theorem

```lean
theorem ge_prior (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (live : ¬ Origin Q e) (loc : rb_local Q e o)
    (m : sc_pair Q M N) (p : sc_pair Q U V) (ea : M e a) (eb : U e b)
    (by' : M b y) (az : U a z) : SameRow Q y z
```

## ReturnGeoContact

### [ge_contact_active](ReturnGeoContact.lean#L43)

Theorem

```lean
theorem ge_contact_active (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e o) : ¬ sx_quiet Q e e
```

### [ge_contact_avoid](ReturnGeoContact.lean#L52)

Theorem

```lean
theorem ge_contact_avoid (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e o) (off : sx_quiet Q e o)
    (p : sc_pair Q M N) (ox : M o x) : ¬ Q o x
```

### [ge_contact_exception](ReturnGeoContact.lean#L85)

Theorem

```lean
theorem ge_contact_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o
```

### [ge_contact_image](ReturnGeoContact.lean#L66)

Theorem

```lean
theorem ge_contact_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o) (off : sx_quiet Q e o)
    (d : rb_turn Q D) (oy : D o y) (ey : Aligned Q e y) : y=o
```

### [ge_contact_off](ReturnGeoContact.lean#L35)

Theorem

```lean
theorem ge_contact_off (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o) :
    sx_quiet Q e o
```

## ReturnGeoContactTwo

### [ge_contact_two](ReturnGeoContactTwo.lean#L36)

Theorem

```lean
theorem ge_contact_two (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ f t, Q f f ∧ ¬ Q f e ∧ Q t e ∧ Q t f ∧
      ∀ z, Q z e → SameRow Q t z ∨ z=e
```

## ReturnGeoContactOrigin

### [ge_contact_moving](ReturnGeoContactOrigin.lean#L36)

Theorem

```lean
theorem ge_contact_moving (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : ¬ rb_still Q e
```

### [ge_contact_origin](ReturnGeoContactOrigin.lean#L87)

Theorem

```lean
theorem ge_contact_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o
```

## ReturnGeoContactSolve

### [ge_contact_equal](ReturnGeoContactSolve.lean#L61)

Theorem

```lean
theorem ge_contact_equal (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e e) (loc : rb_local Q e e)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x e) :
    ∀ x y, Q x y
```

### [ge_contact_iff](ReturnGeoContactSolve.lean#L95)

Theorem

```lean
theorem ge_contact_iff :
    rb_constraints Q e o ↔
    (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
    (∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o
```

### [ge_contact_solve](ReturnGeoContactSolve.lean#L42)

Theorem

```lean
theorem ge_contact_solve (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o) :
    ir_base Q e o ∧ sc_cycle Q e o
```

### [ge_contact_test](ReturnGeoContactSolve.lean#L35)

Theorem

```lean
theorem ge_contact_test (g : ir_base Q e o) :
    ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o
```

## ReturnGeoShift

### [ge_origin](ReturnGeoShift.lean#L74)

Theorem

```lean
theorem ge_origin (sym : ∀ x y, Q x y → Q y x)
    (neq : e≠o) (shift : ge_shift Q e o) (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    Origin Q o
```

### [ge_shift](ReturnGeoShift.lean#L37)

Definition

```lean
def ge_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t) ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### [ge_shift_iff](ReturnGeoShift.lean#L42)

Theorem

```lean
theorem ge_shift_iff (sym : ∀ x y, Q x y → Q y x) :
    ge_shift Q e o ↔ rb_shift Q e o ∧
      ∀ y, (∃ t, Radial Q e t ∧ Q y t) ∨ Same Q e y o
```

### [ge_turns](ReturnGeoShift.lean#L64)

Theorem

```lean
theorem ge_turns (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y
```

## ReturnGeoDatum

### [ge_binary](ReturnGeoDatum.lean#L65)

Theorem

```lean
theorem ge_binary :
    ge_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [ge_datum](ReturnGeoDatum.lean#L36)

Definition

```lean
def ge_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ∃ e o, e≠o ∧ ge_shift Q e o ∧ ge_axis Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

### [ge_equiv](ReturnGeoDatum.lean#L58)

Theorem

```lean
theorem ge_equiv : ge_datum Q ↔ ir_datum Q
```

### [ge_marked](ReturnGeoDatum.lean#L40)

Theorem

```lean
theorem ge_marked :
    ((∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ ge_axis Q e o ∧
      ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ↔
    ir_base Q e o ∧ sc_cycle Q e o
```

## ReturnGeoMixed

### [ge_probe_motion](ReturnGeoMixed.lean#L84)

Theorem

```lean
theorem ge_probe_motion (r : ReturnsAt K e f o) {u : Vec} (test : ge_samples r.spine u) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let C := ordered_compact p u
    ordered_eq2 (C (B z)).2 (B (C z)).2
```

### [ge_reverse](ReturnGeoMixed.lean#L44)

Theorem

```lean
theorem ge_reverse (r : ReturnsAt K e f o) (u v : Vec) (x y : Vec3) :
    let p := r.spine
    let C := ordered_compact p u
    let B := ordered_boost p v
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (C (B x)) y) (ng p (P x (B (C y)))) ∧
    eqc (H (C (B x)) y) (ng p (H x (B (C y))))
```

### [ge_samples](ReturnGeoMixed.lean#L74)

Definition

```lean
def ge_samples (p : Spine Q e f o) (u : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let E := polar_code_one Q e
  let Z := Zc p
  let U := (E,Z)
  let z := (Z,U)
  let A := fun x => ordered_compact p u (ordered_boost p U x)
  let P := joint_positive p
  let test := fun y => eqc (P (A z) y) (ng p (P z (A y)))
  test z ∧ test (Z,Z,E)
```

### [ge_skew_product](ReturnGeoMixed.lean#L58)

Theorem

```lean
theorem ge_skew_product (r : ReturnsAt K e f o) {u v : Vec}
    (comm : ∀ x, ordered_eq3 (ordered_compact r.spine u (ordered_boost r.spine v x))
      (ordered_boost r.spine v (ordered_compact r.spine u x))) (x y : Vec3) :
    let p := r.spine
    let A := fun z => ordered_compact p u (ordered_boost p v z)
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y)))
```

## ReturnGeoDirection

### [ge_both](ReturnGeoDirection.lean#L73)

Theorem

```lean
theorem ge_both (r : ReturnsAt K e f o) {u : Vec}
    (sk : eqc (polar_code_star r.spine u.1) (ng r.spine u.1))
    (off : eqc u.2 (Zc r.spine)) (x y : Vec3) :
    let p := r.spine
    let A := fun z => ordered_compact p u (ordered_boost p (Ec,Zc p) z)
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y)))
```

### [ge_direction](ReturnGeoDirection.lean#L43)

Theorem

```lean
theorem ge_direction (r : ReturnsAt K e f o) {u : Vec} (test : ge_samples r.spine u) :
    let p := r.spine
    eqc (polar_code_star p u.1) (ng p u.1) ∧ eqc u.2 (Zc p)
```

### [ge_samples_iff](ReturnGeoDirection.lean#L87)

Theorem

```lean
theorem ge_samples_iff (r : ReturnsAt K e f o) (u : Vec) :
    ge_samples r.spine u ↔
      eqc (polar_code_star r.spine u.1) (ng r.spine u.1) ∧ eqc u.2 (Zc r.spine)
```

### [ge_scalar_commutes](ReturnGeoDirection.lean#L60)

Theorem

```lean
theorem ge_scalar_commutes (r : ReturnsAt K e f o) {u v : Vec} {a : Rc}
    (sk : eqc (polar_code_star r.spine a) (ng r.spine a))
    (sc : ordered_eq2 u (ordered_scale r.spine a v)) (x : Vec3) :
    let p := r.spine
    let C := ordered_compact p u
    let B := ordered_boost p v
    ordered_eq3 (C (B x)) (B (C x))
```

## ReturnGeoPhase

### [ge_difference](ReturnGeoPhase.lean#L43)

Theorem

```lean
theorem ge_difference (r : ReturnsAt K e f o) {a : Rc}
    (moved : ¬ eqc (polar_code_star r.spine a) a) :
    let p := r.spine
    let b := polar_code_add p a (ng p (polar_code_star p a))
    eqc (polar_code_star p b) (ng p b) ∧ ¬ eqc b (Zc p)
```

### [ge_nonreal](ReturnGeoPhase.lean#L65)

Theorem

```lean
theorem ge_nonreal (r : ReturnsAt K e f o) :
    let p := r.spine
    let Z := Zc p
    (∃ u, ge_samples p u ∧ ¬ ordered_eq2 u (Z,Z)) ↔
      ∃ a, ¬ eqc (polar_code_star p a) a
```

### [ge_normalized](ReturnGeoPhase.lean#L83)

Theorem

```lean
theorem ge_normalized (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let C := ordered_compact p
    let M := ordered_act p (ng p Ec)
    (∃ u, ge_samples p u ∧ eqc (C u (C u z)).2.1 (M (B (B z))).2.1) ↔
      ∃ d, ordered_products p d
```

### [ge_selected](ReturnGeoPhase.lean#L101)

Theorem

```lean
theorem ge_selected (r : ReturnsAt K e f o) {d : Vec → Vec}
    (good : ordered_products r.spine d) :
    let p := r.spine
    let U := (Ec,Zc p)
    let u := d U
    ge_samples p u ∧ ¬ ordered_eq2 u (Zc p,Zc p) ∧
    ordered_phase p u.1 ∧ (∀ v, ordered_eq2 (d v) (ordered_scale p u.1 v)) ∧
    (∀ b, ordered_phase p b ↔ eqc b u.1 ∨ eqc b (ng p u.1)) ∧
    ∀ v x y,
      let A := fun z => ordered_compact p (d v) (ordered_boost p v z)
      let P := joint_positive p
      let H := joint_negative p
      eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y)))
```

## ReturnGeoCounter

### [ge_counter_add](ReturnGeoCounter.lean#L412)

Definition

```lean
def ge_counter_add (c : GCL) (x : GCPt) : GCPt := by
  cases x with
  | none => exact none
  | some p => exact some (p.1,c ⊞ᶜ p.2)
```

### [ge_counter_address](ReturnGeoCounter.lean#L366)

Theorem

```lean
theorem ge_counter_address (i : GCDir) :
    ∃ a, Radial GCQ GCE a ∧ Same GCQ GCE (some (i,none)) a
```

### [ge_counter_assoc](ReturnGeoCounter.lean#L61)

Theorem

```lean
theorem ge_counter_assoc (a b c : GCL) : (a ⊞ᶜ b) ⊞ᶜ c = a ⊞ᶜ (b ⊞ᶜ c)
```

### [ge_counter_back](ReturnGeoCounter.lean#L103)

Theorem

```lean
theorem ge_counter_back (a b : GCDir) : a ⊕ᶜ (a ⊕ᶜ b) = b
```

### [ge_counter_cancel](ReturnGeoCounter.lean#L81)

Theorem

```lean
theorem ge_counter_cancel {a b c : GCL} (eq : a ⊞ᶜ c = b ⊞ᶜ c) : a=b
```

### [ge_counter_comm](ReturnGeoCounter.lean#L58)

Theorem

```lean
theorem ge_counter_comm (a b : GCL) : a ⊞ᶜ b = b ⊞ᶜ a
```

### [ge_counter_common](ReturnGeoCounter.lean#L310)

Theorem

```lean
theorem ge_counter_common {M N : GCPt → GCPt → Prop} (p : sc_pair GCQ M N)
    {i j : GCDir} {a b c : GCL} (ne : i≠j)
    (x : M (some (i,a)) (some (i,b))) (y : M (some (j,a)) (some (j,c))) :
    b=c
```

### [ge_counter_displace](ReturnGeoCounter.lean#L106)

Theorem

```lean
theorem ge_counter_displace (a b c : GCDir) :
    (a ⊕ᶜ b) ⊕ᶜ (a ⊕ᶜ c) = b ⊕ᶜ c
```

### [ge_counter_distinct](ReturnGeoCounter.lean#L205)

Theorem

```lean
theorem ge_counter_distinct {i j : GCDir} (ne : i≠j) (a b : GCL) :
    ∃ z, GCQ (some (i,a)) z ∧ GCQ (some (j,b)) z
```

### [ge_counter_double](ReturnGeoCounter.lean#L66)

Theorem

```lean
theorem ge_counter_double (a : GCL) : ge_counter_neg a ⊞ᶜ ge_counter_neg a = a
```

### [ge_counter_edge](ReturnGeoCounter.lean#L171)

Definition

```lean
def ge_counter_edge (x y : GCPt) : Prop :=
  ∃ i a j b, x=some (i,a) ∧ y=some (j,b) ∧ i ⊕ᶜ j ≠ GCA ∧ a ⊞ᶜ b = GCW (i ⊕ᶜ j)
```

### [ge_counter_empty](ReturnGeoCounter.lean#L193)

Theorem

```lean
theorem ge_counter_empty : Origin GCQ none
```

### [ge_counter_exchange](ReturnGeoCounter.lean#L77)

Theorem

```lean
theorem ge_counter_exchange (a b c : GCL) :
    (a ⊞ᶜ b) ⊞ᶜ (ge_counter_neg a ⊞ᶜ c) = b ⊞ᶜ c
```

### [ge_counter_fixed](ReturnGeoCounter.lean#L298)

Theorem

```lean
theorem ge_counter_fixed {M N : GCPt → GCPt → Prop} (p : sc_pair GCQ M N)
    {i : GCDir} {a : GCL} {z : GCPt} (h : M (some (i,a)) z) :
    ∃ b, z=some (i,b)
```

### [ge_counter_group](ReturnGeoCounter.lean#L94)

Theorem

```lean
theorem ge_counter_group (a b c : GCDir) : (a ⊕ᶜ b) ⊕ᶜ c = a ⊕ᶜ (b ⊕ᶜ c)
```

### [ge_counter_id](ReturnGeoCounter.lean#L100)

Theorem

```lean
theorem ge_counter_id (a : GCDir) : GCZ ⊕ᶜ a = a
```

### [ge_counter_independent](ReturnGeoCounter.lean#L510)

Theorem

```lean
theorem ge_counter_independent :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ rb_local Q e o ∧
      (∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
        ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) ∧
      e≠o ∧ (∀ x, Origin Q x ↔ x=o) ∧ Q e e ∧ ¬ Q o e ∧ ¬ rb_still Q e ∧
      ¬ sx_quiet Q e e ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Radial Q e x) ∧
      (¬ ∃ P, Generation.Parallel Q P ∧ P o e) ∧ ¬ rb_shift Q e o ∧ ¬ rr_datum Q
```

### [ge_counter_inv](ReturnGeoCounter.lean#L71)

Theorem

```lean
theorem ge_counter_inv (a b : GCL) : a ⊞ᶜ (ge_counter_neg a ⊞ᶜ b) = b
```

### [ge_counter_layer](ReturnGeoCounter.lean#L277)

Theorem

```lean
theorem ge_counter_layer (x : GCPt) :
    sx_next GCQ (sx_quiet GCQ GCE) x ↔ Radial GCQ GCE x
```

### [ge_counter_line](ReturnGeoCounter.lean#L240)

Theorem

```lean
theorem ge_counter_line {i j : GCDir} {a b : GCL} :
    Aligned GCQ (some (i,a)) (some (j,b)) ↔ i=j
```

### [ge_counter_links](ReturnGeoCounter.lean#L183)

Theorem

```lean
theorem ge_counter_links {i j : GCDir} {a b : GCL} :
    GCQ (some (i,a)) (some (j,b)) ↔
      i ⊕ᶜ j ≠ GCA ∧ a ⊞ᶜ b = GCW (i ⊕ᶜ j)
```

### [ge_counter_live](ReturnGeoCounter.lean#L201)

Theorem

```lean
theorem ge_counter_live (i : GCDir) (a : GCL) : ¬ Origin GCQ (some (i,a))
```

### [ge_counter_local](ReturnGeoCounter.lean#L448)

Theorem

```lean
theorem ge_counter_local : rb_local GCQ GCE none
```

### [ge_counter_mate](ReturnGeoCounter.lean#L197)

Theorem

```lean
theorem ge_counter_mate (i j : GCDir) (a : GCL) (ok : i ⊕ᶜ j ≠ GCA) :
    ∃ b : GCL, GCQ (some (i,a)) (some (j,b))
```

### [ge_counter_motion](ReturnGeoCounter.lean#L419)

Theorem

```lean
theorem ge_counter_motion (c : GCL) : LineMotion GCQ (fun x y => GCM c x=y)
```

### [ge_counter_moves](ReturnGeoCounter.lean#L474)

Theorem

```lean
theorem ge_counter_moves : ¬ rb_still GCQ GCE
```

### [ge_counter_neg](ReturnGeoCounter.lean#L56)

Definition

```lean
def ge_counter_neg (a : GCL) : GCL := a ⊞ᶜ a
```

### [ge_counter_no_parallel](ReturnGeoCounter.lean#L484)

Theorem

```lean
theorem ge_counter_no_parallel :
    ¬ ∃ P, Generation.Parallel GCQ P ∧ P none GCE
```

### [ge_counter_null](ReturnGeoCounter.lean#L237)

Theorem

```lean
theorem ge_counter_null (x : GCPt) : Radial GCQ x none
```

### [ge_counter_pair](ReturnGeoCounter.lean#L434)

Theorem

```lean
theorem ge_counter_pair (c : GCL) :
    sc_pair GCQ (fun x y => GCM c x=y) (fun x y => GCM (ge_counter_neg c) x=y)
```

### [ge_counter_quiet](ReturnGeoCounter.lean#L263)

Theorem

```lean
theorem ge_counter_quiet {i j : GCDir} {a b : GCL} :
    sx_quiet GCQ (some (i,a)) (some (j,b)) ↔ i ⊕ᶜ j = GCA
```

### [ge_counter_rad](ReturnGeoCounter.lean#L227)

Theorem

```lean
theorem ge_counter_rad {i j : GCDir} {a b : GCL} :
    Radial GCQ (some (i,a)) (some (j,b)) ↔ i=j
```

### [ge_counter_range](ReturnGeoCounter.lean#L116)

Theorem

```lean
theorem ge_counter_range (d : GCDir) (nz : d≠GCZ) (a : GCL) :
    ∃ k, k≠GCA ∧ d ⊕ᶜ k ≠ GCA ∧ a ⊞ᶜ GCW (d ⊕ᶜ k) = GCW k
```

### [ge_counter_rotate](ReturnGeoCounter.lean#L323)

Definition

```lean
def ge_counter_rotate (d : GCDir) (x : GCPt) : GCPt :=
  by cases x with
     | none => exact none
     | some p => exact some (d ⊕ᶜ p.1,p.2)
```

### [ge_counter_self](ReturnGeoCounter.lean#L97)

Theorem

```lean
theorem ge_counter_self (a : GCDir) : a ⊕ᶜ a = GCZ
```

### [ge_counter_share](ReturnGeoCounter.lean#L221)

Theorem

```lean
theorem ge_counter_share {i : GCDir} {a b : GCL} {z : GCPt}
    (xz : GCQ (some (i,a)) z) (yz : GCQ (some (i,b)) z) : a=b
```

### [ge_counter_sum](ReturnGeoCounter.lean#L36)

Definition

```lean
def ge_counter_sum (a b : Option Bool) : Option Bool := by
  cases a with
  | none => exact b
  | some u =>
    cases b with
    | none => exact some u
    | some v =>
      cases u <;> cases v
      · exact some true
      · exact none
      · exact none
      exact some false
```

### [ge_counter_supply](ReturnGeoCounter.lean#L399)

Theorem

```lean
theorem ge_counter_supply (x : GCPt) :
    ∃ y D, rb_turn GCQ D ∧ D x y ∧ Aligned GCQ GCE y ∧
      ∃ u a, D u GCE ∧ Radial GCQ GCE a ∧ Same GCQ GCE u a
```

### [ge_counter_swap](ReturnGeoCounter.lean#L91)

Theorem

```lean
theorem ge_counter_swap (a b : GCDir) : a ⊕ᶜ b = b ⊕ᶜ a
```

### [ge_counter_sym](ReturnGeoCounter.lean#L177)

Theorem

```lean
theorem ge_counter_sym (x y : GCPt) (h : GCQ x y) : GCQ y x
```

### [ge_counter_turn](ReturnGeoCounter.lean#L328)

Theorem

```lean
theorem ge_counter_turn (d : GCDir) :
    rb_turn GCQ (fun x y => ge_counter_rotate d x=y)
```

### [ge_counter_weight](ReturnGeoCounter.lean#L110)

Definition

```lean
def ge_counter_weight (d : GCDir) : GCL :=
  cond d.1 none (cond d.2.1 (some (!d.2.2)) none)
```

### [ge_counter_xor](ReturnGeoCounter.lean#L86)

Definition

```lean
def ge_counter_xor (a b : GCDir) : GCDir :=
  (a.1 ^^ b.1,a.2.1 ^^ b.2.1,a.2.2 ^^ b.2.2)
```

### [ge_counter_zero](ReturnGeoCounter.lean#L64)

Theorem

```lean
theorem ge_counter_zero (a : GCL) : a ⊞ᶜ none = a := by cases a <;> rfl

theorem ge_counter_double (a : GCL) : ge_counter_neg a ⊞ᶜ ge_counter_neg a = a
```

## ReturnGeoDirected

### [ge_direct_ali](ReturnGeoDirected.lean#L108)

Theorem

```lean
theorem ge_direct_ali : Aligned (ge_direct_twist Q J) x y ↔ Aligned Q x y
```

### [ge_direct_bool](ReturnGeoDirected.lean#L43)

Theorem

```lean
theorem ge_direct_bool :
    ∃ R : Bool → Bool → Prop, ge_direct_test R false false ∧
      R true false ∧ ¬ R false true
```

### [ge_direct_map](ReturnGeoDirected.lean#L62)

Definition

```lean
def ge_direct_map (Q J : X → X → Prop) :=
  (∀ x, ∃ y, J x y) ∧ (∀ {x y}, J x y → J y x) ∧
    (∀ {x y z}, J x y → J x z → y=z) ∧
    (∀ {x y}, J x y → ∀ k, Radial Q k x ↔ Radial Q k y)
```

### [ge_direct_org](ReturnGeoDirected.lean#L79)

Theorem

```lean
theorem ge_direct_org : Origin (ge_direct_twist Q J) x ↔ Origin Q x
```

### [ge_direct_quiet](ReturnGeoDirected.lean#L123)

Theorem

```lean
theorem ge_direct_quiet : sx_quiet (ge_direct_twist Q J) k x ↔ sx_quiet Q k x
```

### [ge_direct_ray](ReturnGeoDirected.lean#L87)

Theorem

```lean
theorem ge_direct_ray : Radial (ge_direct_twist Q J) x y ↔ Radial Q x y
```

### [ge_direct_read](ReturnGeoDirected.lean#L73)

Theorem

```lean
theorem ge_direct_read (yz : J y z) :
    ge_direct_twist Q J x y ↔ Q x z
```

### [ge_direct_rows](ReturnGeoDirected.lean#L98)

Theorem

```lean
theorem ge_direct_rows : SameRow (ge_direct_twist Q J) x y ↔ SameRow Q x y
```

### [ge_direct_same](ReturnGeoDirected.lean#L111)

Theorem

```lean
theorem ge_direct_same : Same (ge_direct_twist Q J) k x y ↔ Same Q k x y
```

### [ge_direct_test](ReturnGeoDirected.lean#L38)

Definition

```lean
def ge_direct_test (Q : X → X → Prop) (e o : X) :=
  rb_shift Q e o ∧ rb_local Q e o ∧
  ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
    ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a
```

### [ge_direct_twist](ReturnGeoDirected.lean#L67)

Definition

```lean
def ge_direct_twist (Q J : X → X → Prop) (x y : X) :=
  ∃ z, J y z ∧ Q x z
```

## ReturnGeoDirectedMove

### [ge_direct_back](ReturnGeoDirectedMove.lean#L82)

Theorem

```lean
theorem ge_direct_back (m : sc_pair (ge_direct_twist Q J) M N) :
    ∃ L, sc_pair Q M L
```

### [ge_direct_lift](ReturnGeoDirectedMove.lean#L43)

Theorem

```lean
theorem ge_direct_lift (xy : J x y) (k : X) : Aligned Q k x ↔ Aligned Q k y
```

### [ge_direct_motion](ReturnGeoDirectedMove.lean#L50)

Theorem

```lean
theorem ge_direct_motion (n : LineMotion Q N) :
    LineMotion Q (fun a b => ∃ x y, J a x ∧ J b y ∧ N x y)
```

### [ge_direct_motion_iff](ReturnGeoDirectedMove.lean#L69)

Theorem

```lean
theorem ge_direct_motion_iff : LineMotion (ge_direct_twist Q J) N ↔ LineMotion Q N
```

### [ge_direct_pair](ReturnGeoDirectedMove.lean#L75)

Theorem

```lean
theorem ge_direct_pair (m : sc_pair Q M N) :
    ∃ L, sc_pair (ge_direct_twist Q J) M L
```

### [ge_direct_turn](ReturnGeoDirectedMove.lean#L90)

Theorem

```lean
theorem ge_direct_turn (d : rb_turn Q D)
    (comm : ∀ {x y u v}, D x y → J x u → J y v → D u v) :
    rb_turn (ge_direct_twist Q J) D
```

## ReturnGeoDirectedTransfer

### [ge_direct_local](ReturnGeoDirectedTransfer.lean#L49)

Theorem

```lean
theorem ge_direct_local (sep : ∀ {a b}, SameRow Q a b → a=b) (loc : rb_local Q e o) :
    rb_local (ge_direct_twist Q J) e o
```

### [ge_direct_match](ReturnGeoDirectedTransfer.lean#L84)

Theorem

```lean
theorem ge_direct_match (h : rb_constraints Q e o) (neq : e≠o) :
    ∃ A B : Nat → X → Prop, (∀ n, ∃ x t, A n x ∧ B n t) ∧
      (∀ n x y, A n x → A n y → x=y) ∧
      ∀ n m x t, A n x → B m t → (ge_direct_twist Q J x t ↔ n=m)
```

### [ge_direct_shift](ReturnGeoDirectedTransfer.lean#L62)

Theorem

```lean
theorem ge_direct_shift (unit : J e e)
    (off : ∀ {a b}, J a b → sx_quiet Q e a → sx_quiet Q e b)
    (h : rb_shift Q e o) : rb_shift (ge_direct_twist Q J) e o
```

### [ge_direct_transport](ReturnGeoDirectedTransfer.lean#L74)

Theorem

```lean
theorem ge_direct_transport (sep : ∀ {a b}, SameRow Q a b → a=b)
    (unit : J e e) (off : ∀ {a b}, J a b → sx_quiet Q e a → sx_quiet Q e b)
    (comm : ∀ D, rb_turn Q D → ∀ {x y u v}, D x y → J x u → J y v → D u v)
    (h : rb_constraints Q e o) : ge_direct_test (ge_direct_twist Q J) e o
```

### [ge_direct_walk](ReturnGeoDirectedTransfer.lean#L40)

Theorem

```lean
theorem ge_direct_walk (run : rb_walk Q e b M S a z) :
    ∃ T, rb_walk (ge_direct_twist Q J) e b M T a z ∧ ∀ t, T t ↔ S t
```

## ReturnGeoDirectedSign

### [ge_direct_apply](ReturnGeoDirectedSign.lean#L94)

Theorem

```lean
theorem ge_direct_apply (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b) (dec : ∀ x, Q x (n x) ∨ ¬ Q x (n x))
    (unit : Q e (n e)) (off : ¬ Q f (n f)) (hit : Q e (n f)) (back : ¬ Q f e) :
    let R := ge_direct_twist Q (ge_direct_sign Q n)
    ge_direct_test R e o ∧ R e f ∧ ¬ R f e ∧
    ∃ A B : Nat → X → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
      (∀ i x y, A i x → A i y → x=y) ∧
      ∀ i j x t, A i x → B j t → (R x t ↔ i=j)
```

### [ge_direct_commute](ReturnGeoDirectedSign.lean#L73)

Theorem

```lean
theorem ge_direct_commute (d : rb_turn Q D) (xy : D x y)
    (xu : ge_direct_sign Q n x u) (yv : ge_direct_sign Q n y v) :
    D u v
```

### [ge_direct_off](ReturnGeoDirectedSign.lean#L85)

Theorem

```lean
theorem ge_direct_off (sym : ∀ x y, Q x y → Q y x)
    (xu : ge_direct_sign Q n x u) (q : sx_quiet Q e x) : sx_quiet Q e u
```

### [ge_direct_sign](ReturnGeoDirectedSign.lean#L39)

Definition

```lean
def ge_direct_sign (Q : X → X → Prop) (n : X → X) (x y : X) :=
  (Q x (n x) ∧ y=x) ∨ (¬ Q x (n x) ∧ y=n x)
```

### [ge_direct_sign_map](ReturnGeoDirectedSign.lean#L47)

Theorem

```lean
theorem ge_direct_sign_map (sep : ∀ {a b}, SameRow Q a b → a=b)
    (dec : ∀ x, Q x (n x) ∨ ¬ Q x (n x)) :
    ge_direct_map Q (ge_direct_sign Q n)
```

## ReturnGeoDirectedPlane

### [ge_direct_constants](ReturnGeoDirectedPlane.lean#L87)

Theorem

```lean
theorem ge_direct_constants :
    let R := (Concise.ClaudeModel.Q : Pt F → Pt F → Prop)
    let e := (pe : Pt F)
    let a : Pt F := (𝟙,𝟙)
    R e (ge_direct_neg e) ∧ ¬ R a (ge_direct_neg a) ∧ R e (ge_direct_neg a) ∧ ¬ R a e
```

### [ge_direct_inv](ReturnGeoDirectedPlane.lean#L42)

Theorem

```lean
theorem ge_direct_inv (z : Pt F) : ge_direct_neg (ge_direct_neg z) = z
```

### [ge_direct_motion_sign](ReturnGeoDirectedPlane.lean#L56)

Theorem

```lean
theorem ge_direct_motion_sign :
    let R := (Concise.ClaudeModel.Q : Pt F → Pt F → Prop)
    let H := fun x y : Pt F => y = ge_direct_neg x
    sc_pair R H H
```

### [ge_direct_neg](ReturnGeoDirectedPlane.lean#L40)

Definition

```lean
def ge_direct_neg (z : Pt F) : Pt F := (-z.1,-z.2)
```

### [ge_direct_rad](ReturnGeoDirectedPlane.lean#L45)

Theorem

```lean
theorem ge_direct_rad {z k : Pt F} (r : Radial Concise.ClaudeModel.Q k z) :
    Radial Concise.ClaudeModel.Q k (ge_direct_neg z)
```

## ReturnGeoIndependence

### [ge_diag_turns](ReturnGeoIndependence.lean#L36)

Theorem

```lean
theorem ge_diag_turns (ea : Q e a)
    (rot : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u b, D u e ∧ Radial Q e b ∧ Same Q e u b) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

### [ge_without_shift](ReturnGeoIndependence.lean#L44)

Theorem

```lean
theorem ge_without_shift :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_axis Q e o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ∧
      (∀ x, Origin Q x ↔ x=o) ∧ ¬ rb_still Q e ∧ ¬ ge_shift Q e o ∧ ¬ ge_datum Q
```

### [ge_without_sym](ReturnGeoIndependence.lean#L56)

Theorem

```lean
theorem ge_without_sym {J : X → X → Prop} (p : ge_direct_map Q J)
    (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b)
    (test : ge_direct_test (ge_direct_twist Q J) e o)
    (hit : ge_direct_twist Q J e f) :
    let R := ge_direct_twist Q J
    ge_shift R e o ∧ ge_axis R e o ∧
      ∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D
```

## ReturnGeoDirectedExample

### [ge_direct_complex](ReturnGeoDirectedExample.lean#L85)

Theorem

```lean
theorem ge_direct_complex :
    ∃ (Y : Type) (R : Y → Y → Prop) (e o f : Y),
      e≠o ∧ ge_direct_test R e o ∧ ge_shift R e o ∧ ge_axis R e o ∧
      (∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D) ∧
      R e f ∧ ¬ R f e ∧
      (∀ x, Origin R x ↔ x=o) ∧ (∀ x, ¬ R x x) ∧
      (∀ x y, SameRow R x y → x=y) ∧
      (∃ S : Nat → Y → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t) ∧
      ∃ A B : Nat → Y → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
        (∀ i x y, A i x → A i y → x=y) ∧
        ∀ i j x t, A i x → B j t → (R x t ↔ i=j)
```

### [ge_direct_growth](ReturnGeoDirectedExample.lean#L40)

Theorem

```lean
theorem ge_direct_growth (p : ge_direct_map Q J) (h : rb_constraints Q e o) (neq : e≠o) :
    let R := ge_direct_twist Q J
    ∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
      (∀ x, S i x → S (i+1) x) ∧
      ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t
```

### [ge_direct_witness](ReturnGeoDirectedExample.lean#L53)

Theorem

```lean
theorem ge_direct_witness {neg : X → X} (inv : ∀ x, neg (neg x)=x)
    (pairSign : sc_pair Q (fun x y => y=neg x) (fun x y => y=neg x))
    (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b) (dec : ∀ x, Q x (neg x) ∨ ¬ Q x (neg x))
    (unit : Q e (neg e)) (off : ¬ Q f (neg f)) (hit : Q e (neg f)) (back : ¬ Q f e) :
    let R := ge_direct_twist Q (ge_direct_sign Q neg)
    ge_direct_test R e o ∧ ge_shift R e o ∧ ge_axis R e o ∧
      (∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D) ∧
      R e f ∧ ¬ R f e ∧
      (∀ x, Origin R x ↔ x=o) ∧ (∀ x, ¬ R x x) ∧
      (∀ x y, SameRow R x y → x=y) ∧
      (∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ R y t ∧ ∀ x, S i x → ¬ R x t) ∧
      ∃ A B : Nat → X → Prop, (∀ i, ∃ x t, A i x ∧ B i t) ∧
        (∀ i x y, A i x → A i y → x=y) ∧
        ∀ i j x t, A i x → B j t → (R x t ↔ i=j)
```

## ReturnGeoEntry

### [ge_actions](ReturnGeoEntry.lean#L37)

Theorem

```lean
theorem ge_actions (datum : ge_datum Q) :
    ∃ e, let B := dc_rebuild Q e
    ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let Z := polar_code_zero p
      Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
      (∃ d, ordered_products p d ∧
        let u := d (polar_code_one (Links L) E,Z)
        ge_samples p u ∧ ¬ ordered_eq2 u (Z,Z) ∧ ordered_phase p u.1 ∧
        (∀ v, ordered_eq2 (d v) (ordered_scale p u.1 v)) ∧
        (∀ b, ordered_phase p b ↔ polar_code_eq b u.1 ∨ polar_code_eq b (polar_code_neg p u.1)) ∧
        ∀ v x y,
          let A := fun z => ordered_compact p (d v) (ordered_boost p v z)
          let P := joint_positive p
          let H := joint_negative p
          polar_code_eq (P (A x) y) (polar_code_neg p (P x (A y))) ∧
          polar_code_eq (H (A x) y) (polar_code_neg p (H x (A y)))) ∧
      (¬ ∀ i j, Projective.star (Links L) E i j → i=j) ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (∃ v, (¬ ordered_eq2 v (Z,Z)) ∧
        ¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ v, ¬ ordered_eq2 v (Z,Z) → ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        (∀ x y, polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y)))) ↔
          skew = cond s t (!t)
```

### [ge_closed](ReturnGeoEntry.lean#L106)

Theorem

```lean
theorem ge_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X)
      (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let P := joint_positive p
      let H := joint_negative p
      let Z := polar_code_zero p
      let B := ordered_boost p
      let C := ordered_compact p
      let neg := polar_code_neg p
      ge_datum Q ∧ ir_carry G (dc_rebuild Q e) L ∧
      (∃ a, ¬ polar_code_eq (polar_code_star p a) a) ∧
      ∃ d, ordered_products p d ∧
        (∀ v x y, let A := fun z => C (d v) (B v z)
          polar_code_eq (P (A x) y) (neg (P x (A y))) ∧
          polar_code_eq (H (A x) y) (neg (H x (A y)))) ∧
        ∃ v, ¬ ordered_eq2 v (Z,Z) ∧
          ¬ ordered_eq3 (B v (Z,v)) (C v (Z,v)) ∧
          (∀ x y, polar_code_eq (P (B v x) y) (P x (B v y))) ∧
          (∀ x y, polar_code_eq (P (C v x) y) (neg (P x (C v y)))) ∧
          (∀ x y, polar_code_eq (H (B v x) y) (neg (H x (B v y)))) ∧
          (∀ x y, polar_code_eq (H (C v x) y) (H x (C v y)))
```

### [ge_example](ReturnGeoEntry.lean#L86)

Theorem

```lean
theorem ge_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let B := dc_rebuild Q e
      ge_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧ e≠o ∧
      (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ ir_table B ∧
      (∀ n, fold_record B n (ge_datum Q ∧ Origin Q o ∧ ir_table B)) ∧
      ∀ n, ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
        Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
        (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
        (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1))
```

### [ge_fold](ReturnGeoEntry.lean#L72)

Theorem

```lean
theorem ge_fold (datum : ge_datum Q) :
    ∃ e o, let B := dc_rebuild Q e
    ∀ n, fold_record B n (ge_datum Q ∧ rb_constraints Q e o ∧ e≠o ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      dc_two Q e o ∧ Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (ge_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P))
```
