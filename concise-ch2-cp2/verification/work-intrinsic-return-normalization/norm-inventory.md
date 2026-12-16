# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [norm-audit.json](norm-audit.json).

## ReturnNormAxisBase

### [nr_axis_basic](ReturnNormAxisBase.lean#L67)

Theorem

```lean
theorem nr_axis_basic (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A) :
    (∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) ∧
    (∀ x, Aligned Q e x → Radial Q e x) ∧
    (¬ ∀ y, Aligned Q e y) ∧ sx_quiet Q e o
```

### [nr_axis_cross](ReturnNormAxisBase.lean#L39)

Definition

```lean
def nr_axis_cross (Q : X → X → Prop)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) (D T : X → X → Prop) :=
  ∀ M N, A M N → ∃ x y z v w t,
    Q x y ∧ M x z ∧ D z v ∧ T y w ∧ N w t ∧ Q v t
```

### [nr_axis_datum](ReturnNormAxisBase.lean#L49)

Definition

```lean
def nr_axis_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ∃ e o A, e≠o ∧ ge_shift Q e o ∧ nr_axis_test Q e o A ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ nr_axis_cross Q A D D
```

### [nr_axis_target](ReturnNormAxisBase.lean#L53)

Theorem

```lean
theorem nr_axis_target (live : ¬ Origin Q e) (test : nr_axis_test Q e o A)
    (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [nr_axis_test](ReturnNormAxisBase.lean#L44)

Definition

```lean
def nr_axis_test (Q : X → X → Prop) (e o : X)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N S, A M N ∧ sc_pair Q M N ∧ nr_axis_cross Q A M N ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x
```

## ReturnNormAxisFixed

### [nr_axis_fixed](ReturnNormAxisFixed.lean#L39)

Theorem

```lean
theorem nr_axis_fixed (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (m : sc_pair Q M N) (xu : M x u) (same : SameRow Q x u) (xw : Q x w)
    (yz : M y z) : SameRow Q y z
```

### [nr_axis_seed](ReturnNormAxisFixed.lean#L73)

Theorem

```lean
theorem nr_axis_seed (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (right : ∀ y, ∃ x, T x y)
    (cross : nr_axis_cross Q A D T) (sel : A M N) (m : sc_pair Q M N)
    (p : sc_pair Q (ir_push (Reverse D) M) (ir_push (Reverse T) N))
    (xy : M x y) (xz : ir_push (Reverse D) M x z) : SameRow Q y z
```

## ReturnNormAxisLift

### [nr_axis_all](ReturnNormAxisLift.lean#L74)

Theorem

```lean
theorem nr_axis_all (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (left : ∀ x, ∃ y, D x y) (right : ∀ y, ∃ x, D x y)
    (lft : ∀ x, ∃ y, T x y) (rgt : ∀ y, ∃ x, T x y)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (lift : ∀ {U V : X → X → Prop}, sc_pair Q U V →
      sc_pair Q (ir_push (Reverse D) U) (ir_push (Reverse T) V))
    (cross : nr_axis_cross Q A D T) : ge_cross Q e D T
```

### [nr_axis_lift](ReturnNormAxisLift.lean#L38)

Theorem

```lean
theorem nr_axis_lift (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (left : ∀ x, ∃ y, D x y) (right : ∀ y, ∃ x, D x y)
    (rgt : ∀ y, ∃ x, T x y)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (lift : ∀ {U V : X → X → Prop}, sc_pair Q U V →
      sc_pair Q (ir_push (Reverse D) U) (ir_push (Reverse T) V))
    (cross : nr_axis_cross Q A D T)
    (sel : A M N) (m : sc_pair Q M N) (ex : D e x)
    (w : ge_walk Q e M S a) :
    ∃ b u, rb_walk Q e x M S a b ∧ D a u ∧ SameRow Q b u
```

## ReturnNormAxisDatum

### [nr_axis_equiv](ReturnNormAxisDatum.lean#L98)

Theorem

```lean
theorem nr_axis_equiv : nr_axis_datum Q ↔ ir_datum Q
```

### [nr_axis_line](ReturnNormAxisDatum.lean#L37)

Theorem

```lean
theorem nr_axis_line (d : LineMotion Q D) (m : LineMotion Q M) :
    LineMotion Q (ir_push (Reverse D) M)
```

### [nr_axis_marked](ReturnNormAxisDatum.lean#L77)

Theorem

```lean
theorem nr_axis_marked :
    ((∀ x y, Q x y → Q y x) ∧ ∃ A, e≠o ∧ ge_shift Q e o ∧ nr_axis_test Q e o A ∧
      ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ nr_axis_cross Q A D D) ↔
    ir_base Q e o ∧ sc_cycle Q e o
```

### [nr_axis_of](ReturnNormAxisDatum.lean#L73)

Theorem

```lean
theorem nr_axis_of (h : ge_cross Q e D T) : nr_axis_cross Q (sc_pair Q) D T
```

### [nr_axis_pair](ReturnNormAxisDatum.lean#L53)

Theorem

```lean
theorem nr_axis_pair (d : sc_pair Q D T) (m : sc_pair Q M N) :
    sc_pair Q (ir_push (Reverse D) M) (ir_push (Reverse T) N)
```

### [nr_axis_recover](ReturnNormAxisDatum.lean#L59)

Theorem

```lean
theorem nr_axis_recover (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A) :
    ge_axis Q e o
```

### [nr_axis_turn](ReturnNormAxisDatum.lean#L68)

Theorem

```lean
theorem nr_axis_turn (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (d : Bridge Q Q D) (cross : nr_axis_cross Q A D D) : ge_cross Q e D D
```

## ReturnNormProbeEdge

### [nr_probe_edge](ReturnNormProbeEdge.lean#L45)

Theorem

```lean
theorem nr_probe_edge (r : ReturnsAt K e f o) {A : Rc}
    (xu : ordered_geometry_action r.spine A x u)
    (yv : ordered_geometry_action r.spine A y v)
    (xy : Links K x y) (uv : Links K u v) :
    eqc (polar_code_mul r.spine A (polar_code_star r.spine A)) Ec
```

### [nr_probe_normal](ReturnNormProbeEdge.lean#L77)

Theorem

```lean
theorem nr_probe_normal (r : ReturnsAt K e f o) {A : Rc}
    (sk : eqc (polar_code_star r.spine A) (ng r.spine A)) :
    let T := ordered_geometry_action r.spine A
    ordered_phase r.spine A ↔
      ∃ x y u v, Links K x y ∧ T x u ∧ T y v ∧ Links K u v
```

## ReturnNormProbeChord

### [nr_probe_chord](ReturnNormProbeChord.lean#L43)

Theorem

```lean
theorem nr_probe_chord (p : Spine Q e f o) (x y : X) :
    ∃ z, IntrinsicSum Q y z x
```

### [nr_probe_project](ReturnNormProbeChord.lean#L70)

Theorem

```lean
theorem nr_probe_project (r : ReturnsAt K e f o) (A : Vec3) (w : Vec) :
    let p := r.spine
    eqc (joint_positive p A (Zc p,w)) (ordered_h p A.2 w)
```

### [nr_probe_separate](ReturnNormProbeChord.lean#L55)

Theorem

```lean
theorem nr_probe_separate (p : Spine Q e f o) (sum : IntrinsicSum Q y z x)
    (xz : Projective.pairing Q e x z a) (yz : Projective.pairing Q e y z a) :
    SameRow Q x y
```

### [nr_probe_shadow](ReturnNormProbeChord.lean#L80)

Theorem

```lean
theorem nr_probe_shadow (r : ReturnsAt K e f o) {A B : Vec3}
    (ha : ordered_eq2 (ordered_geometry_point r.spine x) A.2)
    (hb : ordered_eq2 (ordered_geometry_point r.spine y) B.2)
    (sum : IntrinsicSum (Links K) y z x) :
    let p := r.spine
    let q := (Zc p,ordered_geometry_point p z)
    eqc (joint_positive p A q) (joint_positive p B q) ↔ ordered_eq2 A.2 B.2
```

## ReturnNormProbeMixed

### [nr_probe_iff](ReturnNormProbeMixed.lean#L57)

Theorem

```lean
theorem nr_probe_iff (r : ReturnsAt K e f o) (s v t : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let C := ordered_compact p
    let B := ordered_boost p
    nr_probe_mixed p s v t ↔ ordered_eq2 (C s (B U z)).2 (B v (C t z)).2
```

### [nr_probe_mixed](ReturnNormProbeMixed.lean#L44)

Definition

```lean
def nr_probe_mixed (p : Spine Q e f o)
    (s v t : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let U := (polar_code_one Q e,Zc p)
  let z := (Zc p,U)
  let C := ordered_compact p
  let B := ordered_boost p
  let P := joint_positive p
  let g := ordered_geometry_point p
  ∃ a b w, ordered_eq2 (g a) (C s (B U z)).2 ∧ ordered_eq2 (g b) (B v (C t z)).2 ∧
    IntrinsicSum Q b w a ∧
    let q := (Zc p,g w)
    eqc (P (C s (B U z)) q) (ng p (P z (C t (B v q))))
```

### [nr_probe_pin](ReturnNormProbeMixed.lean#L82)

Theorem

```lean
theorem nr_probe_pin (r : ReturnsAt K e f o) {u : Vec}
    (test : nr_probe_mixed r.spine u (Ec,Zc r.spine) u) :
    let p := r.spine
    let U := (Ec,Zc p)
    eqc (polar_code_star p u.1) (ng p u.1) ∧
    eqc (ng p (ordered_h p U u)) u.1 ∧ eqc u.2 (Zc p)
```

### [nr_probe_single](ReturnNormProbeMixed.lean#L101)

Theorem

```lean
theorem nr_probe_single (r : ReturnsAt K e f o) (u : Vec) :
    nr_probe_mixed r.spine u (Ec,Zc r.spine) u ↔ ge_samples r.spine u
```

## ReturnNormProbeProducts

### [nr_probe_local](ReturnNormProbeProducts.lean#L46)

Theorem

```lean
theorem nr_probe_local (r : ReturnsAt K e f o) (u : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let T := ordered_geometry_action p u.1
    (nr_probe_mixed p u U u ∧
      ∃ x y a b, Links K x y ∧ T x a ∧ T y b ∧ Links K a b) ↔
    ordered_phase p u.1 ∧ ordered_eq2 u (ordered_scale p u.1 U)
```

### [nr_probe_products](ReturnNormProbeProducts.lean#L85)

Theorem

```lean
theorem nr_probe_products (r : ReturnsAt K e f o) (d : Vec → Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let T := ordered_geometry_image p d
    ordered_products p d ↔
      (∀ v, nr_probe_mixed p (d v) v (d U)) ∧
      ∃ x y a b, Links K x y ∧ T x a ∧ T y b ∧ Links K a b
```

### [nr_probe_scale](ReturnNormProbeProducts.lean#L67)

Theorem

```lean
theorem nr_probe_scale (r : ReturnsAt K e f o) {d : Vec → Vec}
    (test : ∀ v, nr_probe_mixed r.spine (d v) v (d (Ec,Zc r.spine))) :
    let p := r.spine
    let a := (d (Ec,Zc p)).1
    eqc (polar_code_star p a) (ng p a) ∧
    ∀ v, ordered_eq2 (d v) (ordered_scale p a v)
```

## ReturnNormMid

### [nr_mid_skew](ReturnNormMid.lean#L59)

Theorem

```lean
theorem nr_mid_skew (p : Spine Q e f o)
    (xi : Adjoint Q e f x i) (sx : Plus Q e f x i o)
    (yj : Adjoint Q e f y j) (sy : Plus Q e f y j o)
    (mx : Plus Q e f m d x) (ym : Plus Q e f y d m) :
    ∃ b c, Adjoint Q e f m b ∧ Plus Q e f m b o ∧
      Adjoint Q e f d c ∧ Plus Q e f d c o
```

### [nr_mid_sum](ReturnNormMid.lean#L51)

Theorem

```lean
theorem nr_mid_sum (p : Spine Q e f o) (mx : Plus Q e f m d x)
    (ym : Plus Q e f y d m) (xy : Plus Q e f x y a) : Plus Q e f m m a
```

### [nr_midpoint](ReturnNormMid.lean#L34)

Theorem

```lean
theorem nr_midpoint (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ m d, Plus Q e f m d x ∧ Plus Q e f y d m
```

## ReturnNormGap

### [nr_difference](ReturnNormGap.lean#L35)

Theorem

```lean
theorem nr_difference (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : Times Q e f x y e) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (mm : Times Q e f m m a) (dd : Times Q e f d d b) :
    Plus Q e f e b a
```

### [nr_gap](ReturnNormGap.lean#L55)

Theorem

```lean
theorem nr_gap (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : Times Q e f x y e) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (sm : Plus Q e f m b o) (sd : Plus Q e f d c o)
    (mb : Times Q e f m b a) (dc : Times Q e f d c t) :
    Plus Q e f e a t
```

### [nr_reciprocal](ReturnNormGap.lean#L73)

Theorem

```lean
theorem nr_reciprocal (r : ReturnsAt K e f o) (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m) :
    let Q := Links K
    ∃ b c a t, Adjoint Q e f m b ∧ Plus Q e f m b o ∧
      Adjoint Q e f d c ∧ Plus Q e f d c o ∧
      Times Q e f m b a ∧ Times Q e f d c t ∧ Plus Q e f e a t ∧ ¬ Origin Q t
```

## ReturnNormScale

### [nr_quotient](ReturnNormScale.lean#L49)

Theorem

```lean
theorem nr_quotient (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (sd : Plus Q e f d c o) (dt : Times Q e f d c t)
    (nt : ¬ Origin Q t) (sb : SquareValue Q e f b) (bb : Times Q e f b b t) :
    ∃ i, AxialPhase Q e f o i ∧ Times Q e f i b d
```

### [nr_square](ReturnNormScale.lean#L36)

Theorem

```lean
theorem nr_square (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (dt : Times Q e f d c t)
    (sb : SquareValue Q e f b) (ib : Times Q e f i b d)
    (ph : AxialPhase Q e f o i) : Times Q e f b b t
```

### [nr_unique](ReturnNormScale.lean#L71)

Theorem

```lean
theorem nr_unique (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (dt : Times Q e f d c t) (nt : ¬ Origin Q t)
    (si : AxialPhase Q e f o i) (sb : SquareValue Q e f b) (ib : Times Q e f i b d)
    (sj : AxialPhase Q e f o j) (sa : SquareValue Q e f a) (ja : Times Q e f j a d) :
    j=i ∧ a=b
```

## ReturnNormThermal

### [nr_phase_code](ReturnNormThermal.lean#L55)

Theorem

```lean
theorem nr_phase_code (r : ReturnsAt K e f o) (ph : AxialPhase (Links K) e f o i) :
    ∃ A, ordered_phase r.spine A ∧ A.val i
```

### [nr_products](ReturnNormThermal.lean#L64)

Theorem

```lean
theorem nr_products (r : ReturnsAt K e f o)
    (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m)
    (heat : ∃ w, Temperature.Response K e f m 3 2 w) :
    let p := r.spine
    ∃ A i b, ordered_phase p A ∧ A.val i ∧ SquareValue (Links K) e f b ∧
      Times (Links K) e f i b d ∧ ordered_products p (ordered_scale p A) ∧
      ∀ B j a, ordered_phase p B → B.val j → SquareValue (Links K) e f a →
        Times (Links K) e f j a d → polar_code_eq B A ∧ a=b
```

### [nr_thermal](ReturnNormThermal.lean#L37)

Theorem

```lean
theorem nr_thermal (r : ReturnsAt K e f o) (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m) :
    let Q := Links K
    (∃ w, Temperature.Response K e f m 3 2 w) ↔
      ∃ i b, AxialPhase Q e f o i ∧ SquareValue Q e f b ∧ Times Q e f i b d ∧
        ∀ j a, AxialPhase Q e f o j → SquareValue Q e f a → Times Q e f j a d →
          j=i ∧ a=b
```

## ReturnNormRadius

### [nr_radius](ReturnNormRadius.lean#L36)

Theorem

```lean
theorem nr_radius (p : Spine Q e f o) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (yz : Plus Q e f y z o) (xz : Plus Q e f x z t) : Plus Q e f d d t
```

### [nr_radius_scale](ReturnNormRadius.lean#L47)

Theorem

```lean
theorem nr_radius_scale (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v)
    (iu : Times Q e f i u x) (iv : Times Q e f i v z)
    (mx : Plus Q e f m d x) (ym : Plus Q e f y d m) (yz : Plus Q e f y z o) :
    ∃ b, SquareValue Q e f b ∧ Times Q e f i b d
```

## ReturnNormRealize

### [nr_realize](ReturnNormRealize.lean#L37)

Theorem

```lean
theorem nr_realize (r : ReturnsAt K e f o) (ph : AxialPhase (Links K) e f o i)
    (su : SquareValue (Links K) e f u)
    (uv : Times (Links K) e f u v e) (neq : u≠v) :
    let Q := Links K
    ∃ x y m d b, Times Q e f i u x ∧ K x y o ∧ Times Q e f x y e ∧
      Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧
      SquareValue Q e f b ∧ Times Q e f i b d ∧
      ∃ w, Temperature.Response K e f m 3 2 w
```

### [nr_two](ReturnNormRealize.lean#L73)

Theorem

```lean
theorem nr_two (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) :
    ∃ u v, Plus Q e f e e u ∧ SquareValue Q e f u ∧ Times Q e f u v e ∧ u≠v
```

## ReturnNormSingle

### [nr_exponents](ReturnNormSingle.lean#L50)

Theorem

```lean
theorem nr_exponents (r : ReturnsAt K e f o) :
    nr_meet K e m ↔ ∃ (n k : Nat) (w : X), 0 < k ∧ k+k < n+n+1 ∧
      Temperature.Response K e f m (n+n+1) (k+k) w
```

### [nr_meet](ReturnNormSingle.lean#L37)

Definition

```lean
def nr_meet (K : X → X → X → Prop) (e m : X) :=
  ∃ a y t u, K m m a ∧ K y y t ∧ K t t u ∧ K a e u
```

### [nr_meet_iff](ReturnNormSingle.lean#L40)

Theorem

```lean
theorem nr_meet_iff (r : ReturnsAt K e f o) :
    nr_meet K e m ↔ ∃ w, Temperature.Response K e f m 3 2 w
```

### [nr_single](ReturnNormSingle.lean#L56)

Theorem

```lean
theorem nr_single (r : ReturnsAt K e f o) :
    let Q := Links K
    (∃ D, ordered_products r.spine D) ↔
      ∃ x y m d, K x y o ∧ Times Q e f x y e ∧
        Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧ nr_meet K e m
```

## ReturnNormReversal

### [nr_reversal](ReturnNormReversal.lean#L36)

Definition

```lean
def nr_reversal (K : X → X → X → Prop) (x : X) :=
  ∃ y, HalfTurn (Links K) x y ∧
    ∀ D, Corresponds D K K → Crosses K D → ∀ z, D x z → y=z
```

### [nr_reversal_iff](ReturnNormReversal.lean#L40)

Theorem

```lean
theorem nr_reversal_iff (r : ReturnsAt K e f o) :
    nr_reversal K x ↔ ∃ y, Adjoint (Links K) e f x y ∧ Plus (Links K) e f x y o
```

### [nr_reversal_meet](ReturnNormReversal.lean#L49)

Theorem

```lean
theorem nr_reversal_meet (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (rev : nr_reversal K m) : nr_meet K e m
```

### [nr_reversal_unit](ReturnNormReversal.lean#L64)

Theorem

```lean
theorem nr_reversal_unit (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (rev : nr_reversal K x) (live : ¬ Origin (Links K) x) :
    ∃ i, AxialPhase (Links K) e f o i
```

## ReturnNormFixed

### [nr_fixed](ReturnNormFixed.lean#L36)

Theorem

```lean
theorem nr_fixed (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i)
    (fa : Adjoint (Links K) e f a a) (aa : Times (Links K) e f a a u)
    (eu : Plus (Links K) e f e u t) :
    ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b t
```

### [nr_fixed_div](ReturnNormFixed.lean#L53)

Theorem

```lean
theorem nr_fixed_div (p : Spine Q e f o) (ab : Abelian Q e f)
    (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b) (na : ¬ Origin Q a)
    (ac : Times Q e f a c b) : Adjoint Q e f c c
```

## ReturnNormPlane

### [nr_global](ReturnNormPlane.lean#L64)

Theorem

```lean
theorem nr_global (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [nr_plane](ReturnNormPlane.lean#L37)

Theorem

```lean
theorem nr_plane (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i)
    (fa : Adjoint (Links K) e f a a) (fb : Adjoint (Links K) e f b b)
    (aa : Times (Links K) e f a a u) (bb : Times (Links K) e f b b v)
    (sum : Plus (Links K) e f u v w) (ew : Plus (Links K) e f e w t) :
    ∃ z, SquareValue (Links K) e f z ∧ Times (Links K) e f z z t
```

## ReturnNormLaw

### [nr_expand](ReturnNormLaw.lean#L42)

Theorem

```lean
theorem nr_expand (r : ReturnsAt K e f o) (test : nr_test K) :
    (∃ D, ordered_products r.spine D) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [nr_history](ReturnNormLaw.lean#L69)

Theorem

```lean
theorem nr_history (r : ReturnsAt K e f o) :
    nr_test K ↔ script_sign_history K
```

### [nr_joint](ReturnNormLaw.lean#L53)

Theorem

```lean
theorem nr_joint (r : ReturnsAt K e f o) : nr_test K ↔ positive_joint K
```

### [nr_test](ReturnNormLaw.lean#L37)

Definition

```lean
def nr_test (K : X → X → X → Prop) :=
  (∃ x, nr_reversal K x ∧ ¬ Origin (Links K) x) ∧
    ∃ b e, (∀ z, K b z e) ∧
      ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x
```

### [nr_unmarked](ReturnNormLaw.lean#L73)

Theorem

```lean
theorem nr_unmarked : cl_datum K ↔ WholeComparison K ∧ nr_test K
```

## ReturnNormBridge

### [nr_binary](ReturnNormBridge.lean#L35)

Theorem

```lean
theorem nr_binary :
    nr_axis_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [nr_bridge](ReturnNormBridge.lean#L42)

Theorem

```lean
theorem nr_bridge :
    nr_axis_datum Q ↔
      ∃ (Y : Type) (K : Y → Y → Y → Prop) (G : X → Y → Prop) (e : X) (E : Y),
        Bridge Q (Links K) G ∧ DistinctAxis Q e ∧ G e E ∧
        (∃ b, ∀ z, K b z E) ∧ WholeComparison K ∧ nr_test K
```

### [nr_growth](ReturnNormBridge.lean#L67)

Theorem

```lean
theorem nr_growth (r : ReturnsAt K e f o) :
    nr_test K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

## ReturnNormRead

### [nr_inverse](ReturnNormRead.lean#L64)

Theorem

```lean
theorem nr_inverse (r : ReturnsAt K e f o)
    (rev : nr_reversal K x) (ry : Radial (Links K) e y) (edge : Links K x y) :
    Times (Links K) e f x y e
```

### [nr_observe](ReturnNormRead.lean#L79)

Theorem

```lean
theorem nr_observe (r : ReturnsAt K e f o) :
    let Q := Links K
    let U := (Ec,Zc r.spine)
    (∃ D, ordered_products r.spine D) ↔
      ∃ u x y m d, nr_probe_mixed r.spine u U u ∧ u.1.val x ∧
        Q x y ∧ Radial Q e y ∧ Plus Q e f m d x ∧ Plus Q e f y d m ∧
        ¬ Origin Q m ∧ nr_meet K e m
```

### [nr_read](ReturnNormRead.lean#L44)

Theorem

```lean
theorem nr_read (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    nr_reversal K x ↔ ∃ u, nr_probe_mixed p u U u ∧ u.1.val x
```

## ReturnNormEntry

### [nr_example](ReturnNormEntry.lean#L83)

Theorem

```lean
theorem nr_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      WholeComparison K ∧ nr_test K ∧ nr_axis_datum Q ∧
      (∀ n, fold_record K n (nr_test K ∧ nr_axis_datum Q ∧
        (cl_datum K ↔ WholeComparison K ∧ nr_test K) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))) ∧
      ∃ x y m d A i b, K x y o ∧ Times Q e f x y e ∧
        Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧ nr_meet K e m ∧
        ordered_phase r.spine A ∧ A.val i ∧ SquareValue Q e f b ∧
        Times Q e f i b d ∧ ordered_products r.spine (ordered_scale r.spine A) ∧
        ∀ B j a, ordered_phase r.spine B → B.val j → SquareValue Q e f a →
          Times Q e f j a d → polar_code_eq B A ∧ a=b
```

### [nr_fold](ReturnNormEntry.lean#L37)

Theorem

```lean
theorem nr_fold (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (WholeComparison K) ∧ R (nr_test K) ∧
      R (nr_axis_datum (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ nr_test K) ∧
      R (∀ e f o, ReturnsAt K e f o →
        (nr_test K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [nr_joint_solution](ReturnNormEntry.lean#L60)

Theorem

```lean
theorem nr_joint_solution (whole : WholeComparison K) (test : nr_test K) :
    nr_axis_datum (Links K) ∧
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
    ∃ e f o, ∃ r : ReturnsAt K e f o,
      let p := r.spine
      let U := (polar_code_one (Links K) e,polar_code_zero p)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∃ x y m d, K x y o ∧ Times (Links K) e f x y e ∧
        Plus (Links K) e f m d x ∧ Plus (Links K) e f y d m ∧
        ¬ Origin (Links K) m ∧ nr_meet K e m) ∧
      ∃ D, ordered_products p D ∧
        (∀ v, nr_probe_mixed p (D v) v (D U)) ∧
        ∃ x y a b, Links K x y ∧ ordered_geometry_image p D x a ∧
          ordered_geometry_image p D y b ∧ Links K a b
```
