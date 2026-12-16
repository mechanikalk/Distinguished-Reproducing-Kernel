# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [forced-audit.json](forced-audit.json).

## ReturnForcedExchange

### [fj_base](ReturnForcedExchange.lean#L36)

Definition

```lean
def fj_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ e≠o
```

### [fj_local_axis](ReturnForcedExchange.lean#L40)

Theorem

```lean
theorem fj_local_axis (g : fj_base Q e o M) : ct_axis Q e o
```

### [fj_origin](ReturnForcedExchange.lean#L43)

Theorem

```lean
theorem fj_origin (g : fj_base Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) ∧ ∀ x, rb_still Q x ↔ x=o
```

### [fj_quiet](ReturnForcedExchange.lean#L51)

Theorem

```lean
theorem fj_quiet (g : fj_base Q e o M) : ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

### [fj_move](ReturnForcedExchange.lean#L62)

Theorem

```lean
theorem fj_move (g : fj_base Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x
```

### [fj_pair](ReturnForcedExchange.lean#L71)

Theorem

```lean
theorem fj_pair (g : fj_base Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o
```

### [fj_live](ReturnForcedExchange.lean#L79)

Theorem

```lean
theorem fj_live (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y
```

### [fj_aligned](ReturnForcedExchange.lean#L92)

Theorem

```lean
theorem fj_aligned (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y
```

### [fj_spread](ReturnForcedExchange.lean#L123)

Theorem

```lean
theorem fj_spread (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x
```

### [fj_outside](ReturnForcedExchange.lean#L140)

Theorem

```lean
theorem fj_outside (g : fj_base Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y
```

### [fj_swap_line](ReturnForcedExchange.lean#L153)

Theorem

```lean
theorem fj_swap_line (g : fj_base Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y
```

### [fj_centred](ReturnForcedExchange.lean#L164)

Theorem

```lean
theorem fj_centred (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y
```

### [fj_slide_unit](ReturnForcedExchange.lean#L184)

Theorem

```lean
theorem fj_slide_unit (g : fj_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M)
```

### [fj_reverse](ReturnForcedExchange.lean#L215)

Theorem

```lean
theorem fj_reverse (g : fj_base Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x
```

### [fj_axis_slide](ReturnForcedExchange.lean#L225)

Theorem

```lean
theorem fj_axis_slide (g : fj_base Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a
```

### [fj_begin](ReturnForcedExchange.lean#L248)

Theorem

```lean
theorem fj_begin (g : fj_base Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a
```

### [fj_slides](ReturnForcedExchange.lean#L260)

Theorem

```lean
theorem fj_slides (g : fj_base Q e o M) : Generation.Slides Q
```

### [fj_four_change](ReturnForcedExchange.lean#L270)

Theorem

```lean
theorem fj_four_change (g : fj_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y
```

### [fj_four_separate](ReturnForcedExchange.lean#L283)

Theorem

```lean
theorem fj_four_separate (g : fj_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b
```

### [fj_four_cross](ReturnForcedExchange.lean#L310)

Theorem

```lean
theorem fj_four_cross (g : fj_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) : Generation.Crossing Q e f
```

### [fj_four_partner](ReturnForcedExchange.lean#L337)

Theorem

```lean
theorem fj_four_partner (g : fj_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (cross : Generation.Crossing Q e f) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l
```

### [fj_four](ReturnForcedExchange.lean#L362)

Theorem

```lean
theorem fj_four (g : fj_base Q e o M) : Generation.Four Q
```

### [fj_classify](ReturnForcedExchange.lean#L402)

Theorem

```lean
theorem fj_classify (g : fj_base Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)
```

### [fj_local](ReturnForcedExchange.lean#L406)

Theorem

```lean
theorem fj_local (g : fj_base Q e o M) : rb_local Q e o
```

### [fj_pin](ReturnForcedExchange.lean#L410)

Theorem

```lean
theorem fj_pin (g : fj_base Q e o M) : DistinctAxis Q e
```

### [fj_not_quiet](ReturnForcedExchange.lean#L413)

Theorem

```lean
theorem fj_not_quiet (g : fj_base Q e o M) : ¬ sx_quiet Q e e
```

### [fj_positive](ReturnForcedExchange.lean#L416)

Theorem

```lean
theorem fj_positive (g : fj_base Q e o M) : ∃ t, Radial Q e t ∧ Q e t
```

### [fj_away](ReturnForcedExchange.lean#L419)

Theorem

```lean
theorem fj_away (g : fj_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ¬ Aligned Q e f
```

### [fj_square](ReturnForcedExchange.lean#L430)

Theorem

```lean
theorem fj_square (g : fj_base Q e o M) : rb_square Q e o
```

### [fj_addition](ReturnForcedExchange.lean#L457)

Theorem

```lean
theorem fj_addition (g : fj_base Q e o M) : SumLaws Q o
```

### [fj_pull](ReturnForcedExchange.lean#L490)

Theorem

```lean
theorem fj_pull (g : fj_base Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z
```

### [fj_linear](ReturnForcedExchange.lean#L510)

Theorem

```lean
theorem fj_linear (g : fj_base Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c
```

### [fj_radial](ReturnForcedExchange.lean#L519)

Theorem

```lean
theorem fj_radial (g : fj_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    Radial Q e a
```

### [fj_square_contact](ReturnForcedExchange.lean#L526)

Theorem

```lean
theorem fj_square_contact (g : fj_base Q e o M)
    (rt : Radial Q e t) (et : Q e t) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ U a t ∧ V t b ∧ V b e ∧ Q a b
```

### [fj_commute](ReturnForcedExchange.lean#L543)

Theorem

```lean
theorem fj_commute (g : fj_base Q e o M) (d : sc_pair Q U V) (p : sc_pair Q A B)
    (xy : Chain A U x y) (xz : Chain U A x z) : SameRow Q y z
```

### [fj_exchange](ReturnForcedExchange.lean#L552)

Theorem

```lean
theorem fj_exchange (g : fj_base Q e o M) :
    ∃ a b U V, Radial Q e a ∧ sc_pair Q U V ∧ U a b ∧ U b a ∧ Q a b
```

### [fj_sign](ReturnForcedExchange.lean#L565)

Theorem

```lean
theorem fj_sign (g : fj_base Q e o M) (d : sc_pair Q U V)
    (ab : U a b) (ba : U b a) (hit : Q a b) :
    Q a a ∨ IntrinsicSum Q a b o
```

## ReturnForcedNormal

### [fj_normal_unique](ReturnForcedNormal.lean#L36)

Theorem

```lean
theorem fj_normal_unique (g : fj_base Q e o M) (p : sc_pair Q U V) (q : sc_pair Q A B)
    (na : ¬ Origin Q a) (ab : U a b) (ac : A a c) (eq : SameRow Q b c)
    (xy : U x y) (xz : A x z) : SameRow Q y z
```

### [fj_normal_back](ReturnForcedNormal.lean#L48)

Theorem

```lean
theorem fj_normal_back (g : fj_base Q e o M) (p : sc_pair Q U V)
    (na : ¬ Origin Q a) (ab : U a b) (ba : U b a) :
    sc_pair Q (fun x y => U x y ∨ U y x) V
```

### [fj_normal_alternative](ReturnForcedNormal.lean#L64)

Theorem

```lean
theorem fj_normal_alternative (g : fj_base Q e o M) (p : sc_pair Q U V)
    (ij : U i j) (ji : U j i) :
    (∀ x y, U x y → SameRow Q x y) ∨ IntrinsicSum Q i j o
```

### [fj_normal_transfer](ReturnForcedNormal.lean#L79)

Theorem

```lean
theorem fj_normal_transfer (g : fj_base Q e o M) (d : Bridge Q Q D)
    (ia : D i a) (p : sc_pair Q U V) (ab : U a b) (ba : U b a)
    (hit : Q a b) (ij : U i j) : Q i j
```

### [fj_normal_test](ReturnForcedNormal.lean#L101)

Theorem

```lean
theorem fj_normal_test (g : fj_base Q e o M) (d : Bridge Q Q D)
    (ia : D i a) (p : sc_pair Q U V) (ab : U a b) (ba : U b a)
    (hit : Q a b) (q : sc_pair Q A B) (ax : A a x) (iy : A i y) :
    Q a x ↔ Q i y
```

### [fj_normal](ReturnForcedNormal.lean#L119)

Theorem

```lean
theorem fj_normal (g : fj_base Q e o M) :
    ∃ a i, Radial Q e a ∧ ¬ Origin Q a ∧ ¬ Origin Q i ∧ sx_quiet Q e i ∧
      sx_quiet Q a i ∧ ∀ {U V : X → X → Prop} {x y : X},
        sc_pair Q U V → U a x → U i y → (Q a x ↔ Q i y)
```

## ReturnForcedSplit

### [fj_split](ReturnForcedSplit.lean#L36)

Theorem

```lean
theorem fj_split (g : fj_base Q e o M) (ny : ¬ Origin Q y) (nz : ¬ Origin Q z) :
    Aligned Q y z ∨ ∃ p, Q p y ∧ Q p z
```

## ReturnForcedRay

### [fj_access](ReturnForcedRay.lean#L37)

Theorem

```lean
theorem fj_access (g : fj_base Q e o M) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y
```

### [fj_resolve](ReturnForcedRay.lean#L47)

Theorem

```lean
theorem fj_resolve (g : fj_base Q e o M) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x
```

### [fj_perp](ReturnForcedRay.lean#L62)

Theorem

```lean
theorem fj_perp (g : fj_base Q e o M) (x : X) : ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x
```

### [fj_ray](ReturnForcedRay.lean#L73)

Theorem

```lean
theorem fj_ray (g : fj_base Q e o M) (na : ¬ Origin Q a) (nk : ¬ Origin Q k)
    (ka : sx_quiet Q k a) (x : X) : Aligned Q a x ↔ Same Q k o x
```

### [fj_add_ray](ReturnForcedRay.lean#L95)

Theorem

```lean
theorem fj_add_ray (g : fj_base Q e o M) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) (ay : Aligned Q a y) (sum : IntrinsicSum Q x y z) : Aligned Q a z
```

### [fj_lift](ReturnForcedRay.lean#L104)

Theorem

```lean
theorem fj_lift (g : fj_base Q e o M) (ay : Q a y) (x : X) :
    ∃ b, Aligned Q a b ∧ Same Q y x b
```

## ReturnForcedSense

### [fj_sense](ReturnForcedSense.lean#L39)

Definition

```lean
def fj_sense (Q : X → X → Prop) (x y u v : X) :=
  ∀ {P R : X → X → Prop} {s t : X}, sc_pair Q P R → P y s → P v t → (Q x s ↔ Q u t)
```

### [fj_read](ReturnForcedSense.lean#L42)

Theorem

```lean
theorem fj_read (h : fj_sense Q x y u v) : Q x y ↔ Q u v
```

### [fj_reverse_sense](ReturnForcedSense.lean#L45)

Theorem

```lean
theorem fj_reverse_sense (h : fj_sense Q x y u v) : fj_sense Q u v x y
```

### [fj_trans](ReturnForcedSense.lean#L48)

Theorem

```lean
theorem fj_trans (h : fj_sense Q x y u v) (j : fj_sense Q u v a b) :
    fj_sense Q x y a b
```

### [fj_transpose](ReturnForcedSense.lean#L54)

Theorem

```lean
theorem fj_transpose (sym : ∀ a b, Q a b → Q b a) (h : fj_sense Q x y u v) :
    fj_sense Q y x v u
```

### [fj_probe](ReturnForcedSense.lean#L63)

Theorem

```lean
theorem fj_probe (sym : ∀ a b, Q a b → Q b a)
    (r : Same Q y x u) (al : Aligned Q y z) : Q x z ↔ Q u z
```

### [fj_same_sense](ReturnForcedSense.lean#L70)

Theorem

```lean
theorem fj_same_sense (sym : ∀ a b, Q a b → Q b a) (r : Same Q y x u) :
    fj_sense Q x y u y
```

### [fj_at](ReturnForcedSense.lean#L77)

Theorem

```lean
theorem fj_at (g : fj_base Q e o M) (ny : ¬ Origin Q y) (x u : X) :
    fj_sense Q x y u y ↔ Same Q y x u
```

### [fj_both_zero](ReturnForcedSense.lean#L87)

Theorem

```lean
theorem fj_both_zero (sym : ∀ a b, Q a b → Q b a) (zy : Origin Q y)
    (zv : Origin Q v) (x u : X) : fj_sense Q x y u v
```

## ReturnForcedMerge

### [fj_invariant](ReturnForcedMerge.lean#L40)

Theorem

```lean
theorem fj_invariant (g : fj_base Q e o M) (p : sc_pair Q U V) (xu : U x u)
    (yv : V y v) : fj_sense Q x y u v
```

### [fj_realize](ReturnForcedMerge.lean#L52)

Theorem

```lean
theorem fj_realize (g : fj_base Q e o M) (nv : ¬ Origin Q v)
    (s : IntrinsicSum Q x b c) (y : X) :
    ∃ t w r, IntrinsicSum Q t w r ∧ fj_sense Q x y t v ∧
      fj_sense Q b y w v ∧ fj_sense Q c y r v
```

### [fj_merge](ReturnForcedMerge.lean#L87)

Theorem

```lean
theorem fj_merge (g : fj_base Q e o M)
    (h : fj_sense Q x y u v) (j : fj_sense Q b y d v)
    (s : IntrinsicSum Q x b c) (t : IntrinsicSum Q u d a) : fj_sense Q c y a v
```

## ReturnForcedComponents

### [fj_components](ReturnForcedComponents.lean#L39)

Theorem

```lean
theorem fj_components (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (x : X) : ∃ b d r, Aligned Q a b ∧ Aligned Q i d ∧ IntrinsicSum Q b d r ∧ SameRow Q x r
```

### [fj_match](ReturnForcedComponents.lean#L56)

Definition

```lean
def fj_match (Q : X → X → Prop) (o a i b c : X) :=
  (b=o ∧ c=o) ∨ ∃ U V, sc_pair Q U V ∧ U a b ∧ U i c
```

### [fj_partner](ReturnForcedComponents.lean#L59)

Theorem

```lean
theorem fj_partner (g : fj_base Q e o M) (na : ¬ Origin Q a)
    (ab : Aligned Q a b) (i : X) : ∃ c, fj_match Q o a i b c
```

### [fj_scale_second](ReturnForcedComponents.lean#L67)

Theorem

```lean
theorem fj_scale_second (g : fj_base Q e o M) (h : fj_sense Q x a u i)
    (p : fj_match Q o a i b c) : fj_sense Q x b u c
```

### [fj_scale_first](ReturnForcedComponents.lean#L74)

Theorem

```lean
theorem fj_scale_first (g : fj_base Q e o M) (h : fj_sense Q a x i u)
    (p : fj_match Q o a i b c) : fj_sense Q b x c u
```

### [fj_sum_second](ReturnForcedComponents.lean#L79)

Theorem

```lean
theorem fj_sum_second (g : fj_base Q e o M) (h : fj_sense Q y x v u)
    (h' : fj_sense Q y b v d) (s : IntrinsicSum Q x b c) (t : IntrinsicSum Q u d a) :
    fj_sense Q y c v a
```

## ReturnForcedSwap

### [fj_swap](ReturnForcedSwap.lean#L39)

Definition

```lean
def fj_swap (Q : X → X → Prop) (o a i x y : X) :=
  ∃ b c d w r s, fj_match Q o a i b c ∧ fj_match Q o i a d w ∧
    IntrinsicSum Q b d r ∧ IntrinsicSum Q c w s ∧ SameRow Q x r ∧ SameRow Q y s
```

### [fj_swap_back](ReturnForcedSwap.lean#L43)

Theorem

```lean
theorem fj_swap_back (g : fj_base Q e o M) (h : fj_swap Q o a i x y) :
    fj_swap Q o a i y x
```

### [fj_swap_total](ReturnForcedSwap.lean#L54)

Theorem

```lean
theorem fj_swap_total (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (x : X) : ∃ y, fj_swap Q o a i x y
```

### [fj_swap_test](ReturnForcedSwap.lean#L63)

Theorem

```lean
theorem fj_swap_test (g : fj_base Q e o M) (xy : fj_swap Q o a i x y)
    (h : fj_sense Q a u i v) (k : fj_sense Q i u a v) :
    fj_sense Q x u y v
```

### [fj_swap_all](ReturnForcedSwap.lean#L73)

Theorem

```lean
theorem fj_swap_all (g : fj_base Q e o M)
    (h : fj_sense Q a a i i) (k : fj_sense Q i a a i)
    (xu : fj_swap Q o a i x u) (yv : fj_swap Q o a i y v) :
    fj_sense Q x y u v
```

### [fj_swap_turn](ReturnForcedSwap.lean#L82)

Theorem

```lean
theorem fj_swap_turn (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (h : fj_sense Q a a i i) : sc_turn Q (fj_swap Q o a i)
```

### [fj_swap_axis](ReturnForcedSwap.lean#L102)

Theorem

```lean
theorem fj_swap_axis (g : fj_base Q e o M) (a i : X) : fj_swap Q o a i i a
```

## ReturnForcedMotionOrigin

### [fj_axis_hit](ReturnForcedMotionOrigin.lean#L35)

Theorem

```lean
theorem fj_axis_hit (loc : ge_axis Q e o) (neq : e≠o) : ∃ x, Q e x
```

### [fj_axis_meet](ReturnForcedMotionOrigin.lean#L42)

Theorem

```lean
theorem fj_axis_meet (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) :
    ∃ a, Radial Q e a ∧ Q e a
```

### [fj_projection_zero](ReturnForcedMotionOrigin.lean#L51)

Theorem

```lean
theorem fj_projection_zero (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) :
    Origin Q o ∧ ∀ x, Origin Q x → x=o
```

### [fj_projection_cases](ReturnForcedMotionOrigin.lean#L77)

Theorem

```lean
theorem fj_projection_cases (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o
```

## ReturnForcedMotionProject

### [fj_displace](ReturnForcedMotionProject.lean#L34)

Theorem

```lean
theorem fj_displace (g : gr_base Q e o M) :
    ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x
```

### [fj_proj](ReturnForcedMotionProject.lean#L42)

Theorem

```lean
theorem fj_proj (g : gr_base Q e o M) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e x a
```

## ReturnForcedMotionShift

### [fj_align_motion](ReturnForcedMotionShift.lean#L36)

Theorem

```lean
theorem fj_align_motion (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (neq : e≠o) :
    ∃ P, Generation.Parallel Q P ∧ P o e
```

### [fj_calibrate](ReturnForcedMotionShift.lean#L60)

Theorem

```lean
theorem fj_calibrate (sym : ∀ x y, Q x y → Q y x)
    (p : Generation.Parallel Q M) (oe : M o e)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (neq : e≠o) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ ex_shift Q e o (Chain U M)
```

### [fj_shift](ReturnForcedMotionShift.lean#L93)

Theorem

```lean
theorem fj_shift (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (neq : e≠o) :
    ∃ M, ex_shift Q e o M
```

## ReturnForcedMotion

### [fj_single_axis](ReturnForcedMotion.lean#L37)

Theorem

```lean
theorem fj_single_axis (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e e)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (ra : Radial Q e a) : a=e
```

### [fj_single_row](ReturnForcedMotion.lean#L60)

Theorem

```lean
theorem fj_single_row (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e e)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (x y : X) : SameRow Q x y
```

### [fj_free_shift](ReturnForcedMotion.lean#L82)

Theorem

```lean
theorem fj_free_shift (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    e≠o ∧ ∃ M, ex_shift Q e o M
```

## ReturnForcedTurn

### [fj_turn](ReturnForcedTurn.lean#L37)

Theorem

```lean
theorem fj_turn (g : fj_base Q e o M) :
    ∃ a i D, Radial Q e a ∧ ¬ Origin Q a ∧ ¬ Origin Q i ∧ sx_quiet Q e i ∧
      sx_quiet Q a i ∧ rb_turn Q D ∧ D i a ∧ D a i ∧ ge_cross Q e D D
```

### [fj_base_iff](ReturnForcedTurn.lean#L49)

Theorem

```lean
theorem fj_base_iff : fj_base Q e o M ↔ gr_base Q e o M
```

### [fj_trial](ReturnForcedTurn.lean#L61)

Definition

```lean
def fj_trial (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ ge_axis Q e o ∧
  (∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x
```

### [fj_trial_iff](ReturnForcedTurn.lean#L67)

Theorem

```lean
theorem fj_trial_iff : fj_trial Q e o ↔ ∃ M, gr_base Q e o M
```

### [fj_datum](ReturnForcedTurn.lean#L76)

Definition

```lean
def fj_datum (Q : X → X → Prop) := ∃ e o, fj_trial Q e o
```

### [fj_equiv](ReturnForcedTurn.lean#L78)

Theorem

```lean
theorem fj_equiv : fj_datum Q ↔ po_datum Q
```

### [fj_exist](ReturnForcedTurn.lean#L81)

Theorem

```lean
theorem fj_exist : fj_datum Q ↔ ∃ e K L, po_observe Q e K L
```

## ReturnForcedFiniteShift

### [fj_ratio_shift](ReturnForcedFiniteShift.lean#L39)

Theorem

```lean
theorem fj_ratio_shift (g : Expansion Q K e f o B) (s : X)
    (xy : Times Q e f x y a) (yx : Times Q e f y x b) (ne : a≠b) (n : Nat) :
    ∃ w, K o s w ∧ w≠e ∧ ∃ r t u v, Numeral Q e f n r ∧ Times Q e f r y t ∧
      Plus Q e f t b u ∧ Plus Q e f t a v ∧ Times Q e f w v u
```

### [fj_ratio_injective](ReturnForcedFiniteShift.lean#L61)

Theorem

```lean
theorem fj_ratio_injective (p : Spine Q e f o) (ne : c≠e)
    (tx : Plus Q e f t x u) (ty : Plus Q e f t y v) (cv : Times Q e f c v u)
    (sx : Plus Q e f a x i) (sy : Plus Q e f a y j) (cj : Times Q e f c j i) :
    t=a
```

## ReturnForcedFiniteConflict

### [fj_ratio_escape](ReturnForcedFiniteConflict.lean#L38)

Theorem

```lean
theorem fj_ratio_escape (p : Spine Q e f o) (R : Nat → X → Prop)
    (all : ∀ n, ∃ z, R n z)
    (apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow Q z w)
    (fs : Batch S) : ∃ n z, R n z ∧ ∀ t, S t → ¬ SameRow Q z t
```

### [fj_ratio_conflict](ReturnForcedFiniteConflict.lean#L65)

Theorem

```lean
theorem fj_ratio_conflict (g : Expansion Q K e f o B) (s : X) (h : OrderConflict Q e f)
    (fs : Batch S) : ∃ z, K o s z ∧ ∀ t, S t → ¬ SameRow Q z t
```

### [fj_ratio_abelian](ReturnForcedFiniteConflict.lean#L89)

Theorem

```lean
theorem fj_ratio_abelian (g : Expansion Q K e f o B) (s : X) (fs : Batch S)
    (cover : ∀ z, K o s z → ∃ t, S t ∧ SameRow Q z t) : Abelian Q e f
```

## ReturnForcedFiniteKeep

### [fj_finite](ReturnForcedFiniteKeep.lean#L38)

Theorem

```lean
theorem fj_finite (h : kp_answer Q e o L) (s : X) (fs : Batch S)
    (cover : ∀ z, L o s z → ∃ t, S t ∧ SameRow Q z t) : dg_base Q e o
```

### [fj_from_stage](ReturnForcedFiniteKeep.lean#L53)

Theorem

```lean
theorem fj_from_stage (h : kp_answer Q e o L) (so : S o)
    {T : X → Prop} (ft : Batch T) (step : ∀ x, Growth.Step L S x → T x) :
    dg_base Q e o ∧ WholeComparison L
```

### [fj_keep](ReturnForcedFiniteKeep.lean#L62)

Theorem

```lean
theorem fj_keep (h : kp_answer Q e o L)
    (growth : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T) :
    po_keep Q e o L
```

### [fj_two](ReturnForcedFiniteKeep.lean#L72)

Theorem

```lean
theorem fj_two (h : kp_answer Q e o L)
    (grow : ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) : po_keep Q e o L
```

## ReturnForcedFiniteExpansion

### [fj_expand](ReturnForcedFiniteExpansion.lean#L39)

Theorem

```lean
theorem fj_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (apart : ∃ x y, ¬ SameRow (Links (SaturatedRead K e f (JointRead K e f o))) x y)
    (diag : ∀ x, ∃ z, SaturatedRead K e f (JointRead K e f o) x x z) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o)
```

### [fj_retained](ReturnForcedFiniteExpansion.lean#L80)

Theorem

```lean
theorem fj_retained (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (apart : ∃ x y, ¬ SameRow (Links L) x y) (diag : ∀ x, ∃ z, L x x z) :
    kp_answer Q e o L
```

### [fj_grown](ReturnForcedFiniteExpansion.lean#L96)

Theorem

```lean
theorem fj_grown (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (grow : ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) : kp_answer Q e o L
```

## ReturnForcedFiniteTrial

### [fj_criterion](ReturnForcedFiniteTrial.lean#L39)

Theorem

```lean
theorem fj_criterion : po_keep Q e o L ↔ FullReply (kp_seed Q e o) L ∧
    Equivalent Q (Links L) ∧ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T
```

### [fj_stage_productive](ReturnForcedFiniteTrial.lean#L49)

Theorem

```lean
theorem fj_stage_productive (w : Trial K e f o)
    (eq : L = SaturatedRead K e f (JointRead K e f o))
    (live : ∃ x, S x) {T : X → Prop} (ext : cl_larger L S T) : FullReply K L
```

### [fj_raw_criterion](ReturnForcedFiniteTrial.lean#L61)

Theorem

```lean
theorem fj_raw_criterion : po_keep Q e o L ↔
    (∃ f, Trial (kp_seed Q e o) e f o ∧
      L = SaturatedRead (kp_seed Q e o) e f (JointRead (kp_seed Q e o) e f o)) ∧
    Equivalent Q (Links L) ∧ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T
```

## ReturnForcedCell

### [fj_seed_live](ReturnForcedCell.lean#L39)

Theorem

```lean
theorem fj_seed_live (w : Trial K e f o)
    (eq : L = SaturatedRead K e f (JointRead K e f o))
    (edge : Links L x y) : FullReply K L ∧ ∃ c a, ConstantRow L c a
```

### [fj_cell](ReturnForcedCell.lean#L51)

Definition

```lean
def fj_cell (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  (∃ x y, Q x y) ∧
  (∃ f, Trial (kp_seed Q e o) e f o ∧
    L = SaturatedRead (kp_seed Q e o) e f (JointRead (kp_seed Q e o) e f o)) ∧
  Equivalent Q (Links L) ∧
  ∃ s S, Batch S ∧ ∀ z, L o s z → ∃ t, S t ∧ SameRow Q z t
```

### [fj_answers](ReturnForcedCell.lean#L58)

Theorem

```lean
theorem fj_answers (h : fj_cell Q e o L) :
    kp_answer Q e o L ∧ dg_base Q e o ∧ WholeComparison L ∧
      (∀ a, dg_uniform L a ↔ a=e) ∧
      Agree L (Dual Q e true) ∧ Agree (sh_table L) (Dual Q e false)
```

### [fj_witness](ReturnForcedCell.lean#L69)

Theorem

```lean
theorem fj_witness (h : kp_answer Q e o L) (wh : WholeComparison L) :
    ∃ f, ReturnsAt L e f o
```

### [fj_cell_back](ReturnForcedCell.lean#L77)

Theorem

```lean
theorem fj_cell_back (h : kp_answer Q e o L) (wh : WholeComparison L) : fj_cell Q e o L
```

### [fj_cell_iff](ReturnForcedCell.lean#L90)

Theorem

```lean
theorem fj_cell_iff : fj_cell Q e o L ↔ kp_answer Q e o L ∧ WholeComparison L
```

### [fj_star_iff](ReturnForcedCell.lean#L94)

Theorem

```lean
theorem fj_star_iff : po_keep Q e o L ↔ fj_cell Q e o L ∧ cl_star L e
```

## ReturnForcedGap

### [fj_weak](ReturnForcedGap.lean#L38)

Theorem

```lean
theorem fj_weak : (∃ L, fj_cell Q e o L) ↔ dg_base Q e o
```

### [fj_gap](ReturnForcedGap.lean#L49)

Theorem

```lean
theorem fj_gap (h : fj_cell Q e o L) :
    (fj_datum Q ↔ cl_star L e) ∧ (cl_star L e ↔ po_keep Q e o L) ∧
    (po_keep Q e o L ↔ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T)
```

### [fj_independent](ReturnForcedGap.lean#L75)

Theorem

```lean
theorem fj_independent (h : fj_cell Q e o L) (r : FullReply (kp_seed Q e o) K) :
    Agree L K ∧ Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
    (∀ a, dg_uniform K a ↔ a=e) ∧ (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
    (cl_star L e ↔ cl_star K e)
```

## ReturnForcedRepeat

### [fj_twice](ReturnForcedRepeat.lean#L39)

Definition

```lean
def fj_twice (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ P R b, sc_pair Q P R ∧ P e b ∧ P b a
```

### [fj_twice_of](ReturnForcedRepeat.lean#L42)

Theorem

```lean
theorem fj_twice_of (g : gr_base Q e o M) : fj_twice Q e o
```

### [fj_walk](ReturnForcedRepeat.lean#L51)

Theorem

```lean
theorem fj_walk (h : fj_cell Q e o L) (two : fj_twice Q e o) : ge_axis Q e o
```

### [fj_walk_suffices](ReturnForcedRepeat.lean#L67)

Theorem

```lean
theorem fj_walk_suffices (h : fj_cell Q e o L) (loc : ge_axis Q e o) :
    ∃ M, gr_return Q e o M
```

### [fj_repeat](ReturnForcedRepeat.lean#L78)

Theorem

```lean
theorem fj_repeat (h : fj_cell Q e o L) :
    (fj_datum Q ↔ fj_twice Q e o) ∧ (fj_twice Q e o ↔ ge_axis Q e o) ∧
    (cl_star L e ↔ fj_twice Q e o) ∧
    (fj_twice Q e o ↔ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T)
```

## ReturnForcedRun

### [fj_eval](ReturnForcedRun.lean#L37)

Definition

```lean
def fj_eval (Q : X → X → Prop) (e f o : X) :=
  let B := kp_seed Q e o
  SaturatedRead B e f (JointRead B e f o)
```

### [fj_test](ReturnForcedRun.lean#L43)

Definition

```lean
def fj_test (Q : X → X → Prop) (e f o : X) :=
  Trial (kp_seed Q e o) e f o ∧ Equivalent Q (Links (fj_eval Q e f o)) ∧
  ∀ x, ∃ T, cl_larger (fj_eval Q e f o) (fun z => z=e ∨ z=x) T
```

### [fj_accept](ReturnForcedRun.lean#L47)

Theorem

```lean
theorem fj_accept : po_keep Q e o L ↔ ∃ f, fj_test Q e f o ∧ L=fj_eval Q e f o
```

### [fj_run](ReturnForcedRun.lean#L57)

Definition

```lean
def fj_run (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ fj_test R E F O ∧
    ir_carry G K (fj_eval R E F O) ∧ ir_carry G L (sh_table (fj_eval R E F O))
```

### [fj_run_iff](ReturnForcedRun.lean#L63)

Theorem

```lean
theorem fj_run_iff : fj_run Q e K L ↔ po_observe Q e K L
```

### [fj_solution](ReturnForcedRun.lean#L71)

Theorem

```lean
theorem fj_solution : fj_datum Q ↔ ∃ e K L, fj_run Q e K L
```

### [fj_selection](ReturnForcedRun.lean#L74)

Theorem

```lean
theorem fj_selection (q : fj_datum Q) :
    fj_run Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [fj_again](ReturnForcedRun.lean#L79)

Theorem

```lean
theorem fj_again (h : fj_run Q e K L) :
    fj_datum Q ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

### [fj_record](ReturnForcedRun.lean#L89)

Theorem

```lean
theorem fj_record (h : fj_run Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (fj_datum Q ∧ fj_run Q e K L ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
        (∀ (Y : Type) (R : Y → Y → Prop), fj_datum R ↔ ∃ i A B, fj_run R i A B) ∧
        (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (B : Y → Y → Y → Prop),
          fj_cell R i j B → (fj_datum R ↔ fj_twice R i j)) ∧
        (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnForcedExamples

### [fj_gap_closed](ReturnForcedExamples.lean#L38)

Theorem

```lean
theorem fj_gap_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop),
      fj_cell Q e o K ∧ WholeComparison K ∧ Agree K (Dual Q e true) ∧
      Agree (sh_table K) (Dual Q e false) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (¬ ∀ x, ∃ T, cl_larger K (fun z => z=e ∨ z=x) T) ∧
      ¬ cl_star K e ∧ ¬ fj_twice Q e o ∧ ¬ fj_datum Q ∧ ¬ ∃ u A B, fj_run Q u A B
```

### [fj_closed](ReturnForcedExamples.lean#L65)

Theorem

```lean
theorem fj_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      fj_datum Q ∧ fj_run Q e K L ∧ (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      ∀ n m, fold_record K n (fold_record L m
        (fj_datum Q ∧ fj_run Q e K L ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
          (∀ (Y : Type) (R : Y → Y → Prop), fj_datum R ↔ ∃ i A B, fj_run R i A B) ∧
          (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (B : Y → Y → Y → Prop),
            fj_cell R i j B → (fj_datum R ↔ fj_twice R i j)) ∧
          (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
