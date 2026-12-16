# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [uniform-audit.json](uniform-audit.json).

## ReturnUniformSpace

### [uf_move](ReturnUniformSpace.lean#L38)

Theorem

```lean
theorem uf_move (g : gr_base Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x
```

### [uf_pair](ReturnUniformSpace.lean#L47)

Theorem

```lean
theorem uf_pair (g : gr_base Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o
```

### [uf_live](ReturnUniformSpace.lean#L55)

Theorem

```lean
theorem uf_live (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y
```

### [uf_aligned](ReturnUniformSpace.lean#L68)

Theorem

```lean
theorem uf_aligned (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y
```

## ReturnUniformFix

### [uf_spread](ReturnUniformFix.lean#L38)

Theorem

```lean
theorem uf_spread (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x
```

### [uf_outside](ReturnUniformFix.lean#L55)

Theorem

```lean
theorem uf_outside (g : gr_base Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y
```

### [uf_swap_line](ReturnUniformFix.lean#L68)

Theorem

```lean
theorem uf_swap_line (g : gr_base Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y
```

### [uf_centred](ReturnUniformFix.lean#L79)

Theorem

```lean
theorem uf_centred (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y
```

## ReturnUniformCorrect

### [uf_compensate](ReturnUniformCorrect.lean#L41)

Theorem

```lean
theorem uf_compensate (ho : Origin L o) (ne : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (m : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xf : L x f) :
    ∃ U V y, LinkedPair K U V ∧ U o o ∧ Chain U M x y ∧ L y f
```

### [uf_slide_unit](ReturnUniformCorrect.lean#L66)

Theorem

```lean
theorem uf_slide_unit (g : gr_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M)
```

## ReturnUniformSlides

### [uf_reverse](ReturnUniformSlides.lean#L36)

Theorem

```lean
theorem uf_reverse (g : gr_base Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x
```

### [uf_axis_slide](ReturnUniformSlides.lean#L46)

Theorem

```lean
theorem uf_axis_slide (g : gr_base Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a
```

### [uf_begin](ReturnUniformSlides.lean#L69)

Theorem

```lean
theorem uf_begin (g : gr_base Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a
```

### [uf_slides](ReturnUniformSlides.lean#L81)

Theorem

```lean
theorem uf_slides (g : gr_base Q e o M) : Generation.Slides Q
```

## ReturnUniformFour

### [uf_four_change](ReturnUniformFour.lean#L37)

Theorem

```lean
theorem uf_four_change (g : gr_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y
```

### [uf_four_separate](ReturnUniformFour.lean#L50)

Theorem

```lean
theorem uf_four_separate (g : gr_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b
```

### [uf_four_cross](ReturnUniformFour.lean#L77)

Theorem

```lean
theorem uf_four_cross (g : gr_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) : Generation.Crossing Q e f
```

### [uf_four_partner](ReturnUniformFour.lean#L104)

Theorem

```lean
theorem uf_four_partner (g : gr_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (cross : Generation.Crossing Q e f) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l
```

### [uf_four](ReturnUniformFour.lean#L129)

Theorem

```lean
theorem uf_four (g : gr_base Q e o M) : Generation.Four Q
```

## ReturnUniformSquare

### [uf_classify](ReturnUniformSquare.lean#L36)

Theorem

```lean
theorem uf_classify (g : gr_base Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)
```

### [uf_local](ReturnUniformSquare.lean#L40)

Theorem

```lean
theorem uf_local (g : gr_base Q e o M) : rb_local Q e o
```

### [uf_pin](ReturnUniformSquare.lean#L44)

Theorem

```lean
theorem uf_pin (g : gr_base Q e o M) : DistinctAxis Q e
```

### [uf_not_quiet](ReturnUniformSquare.lean#L47)

Theorem

```lean
theorem uf_not_quiet (g : gr_base Q e o M) : ¬ sx_quiet Q e e
```

### [uf_positive](ReturnUniformSquare.lean#L50)

Theorem

```lean
theorem uf_positive (g : gr_base Q e o M) : ∃ t, Radial Q e t ∧ Q e t
```

### [uf_away](ReturnUniformSquare.lean#L53)

Theorem

```lean
theorem uf_away (g : gr_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ¬ Aligned Q e f
```

### [uf_square](ReturnUniformSquare.lean#L64)

Theorem

```lean
theorem uf_square (g : gr_base Q e o M) : rb_square Q e o
```

## ReturnUniformAddition

### [uf_addition](ReturnUniformAddition.lean#L39)

Theorem

```lean
theorem uf_addition (g : gr_base Q e o M) : SumLaws Q o
```

### [uf_pull](ReturnUniformAddition.lean#L72)

Theorem

```lean
theorem uf_pull (g : gr_base Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z
```

### [uf_linear](ReturnUniformAddition.lean#L92)

Theorem

```lean
theorem uf_linear (g : gr_base Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c
```

## ReturnUniformExchange

### [uf_radial](ReturnUniformExchange.lean#L36)

Theorem

```lean
theorem uf_radial (g : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    Radial Q e a
```

### [uf_square_contact](ReturnUniformExchange.lean#L43)

Theorem

```lean
theorem uf_square_contact (g : gr_base Q e o M)
    (rt : Radial Q e t) (et : Q e t) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ U a t ∧ V t b ∧ V b e ∧ Q a b
```

### [uf_commute](ReturnUniformExchange.lean#L60)

Theorem

```lean
theorem uf_commute (g : gr_base Q e o M) (d : sc_pair Q U V) (p : sc_pair Q A B)
    (xy : Chain A U x y) (xz : Chain U A x z) : SameRow Q y z
```

### [uf_exchange](ReturnUniformExchange.lean#L69)

Theorem

```lean
theorem uf_exchange (g : gr_base Q e o M) :
    ∃ a b U V, Radial Q e a ∧ sc_pair Q U V ∧ U a b ∧ U b a ∧ Q a b
```

### [uf_sign](ReturnUniformExchange.lean#L82)

Theorem

```lean
theorem uf_sign (g : gr_base Q e o M) (d : sc_pair Q U V)
    (ab : U a b) (ba : U b a) (hit : Q a b) :
    Q a a ∨ IntrinsicSum Q a b o
```

## ReturnUniformChange

### [uf_ray](ReturnUniformChange.lean#L39)

Theorem

```lean
theorem uf_ray (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) (b : X) :
    Radial Q a b ↔ Radial Q e b
```

### [uf_change_track](ReturnUniformChange.lean#L53)

Theorem

```lean
theorem uf_change_track {S : X → Prop}
    (ray : ∀ t, Radial Q a t ↔ Radial Q e t) (w : rb_walk Q e a N S x b) :
    ∃ T, ge_walk Q a N T b ∧ ∀ y, T y ↔ S y
```

### [uf_change_walk](ReturnUniformChange.lean#L66)

Theorem

```lean
theorem uf_change_walk (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (rb : Radial Q a b) :
    b=o ∨ ∃ H J S, sc_pair Q H J ∧ ge_walk Q a H S b ∧ S b ∧ ∀ y, S y → Radial Q b y
```

### [uf_change](ReturnUniformChange.lean#L94)

Theorem

```lean
theorem uf_change (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    a≠o ∧ ge_axis Q a o ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y) ∧
    (∃ f y D, ¬ Origin Q f ∧ sx_quiet Q a f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q a y ∧ ge_cross Q a D D)
```

### [uf_change_base](ReturnUniformChange.lean#L125)

Theorem

```lean
theorem uf_change_base (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    gr_base Q a o (Chain (Reverse V) (Chain M U))
```

## ReturnUniformRigid

### [uf_rigid_names](ReturnUniformRigid.lean#L38)

Theorem

```lean
theorem uf_rigid_names (Q : X → X → Prop) : Generation.Parallel Q (SameRow Q)
```

### [uf_rigid_cases](ReturnUniformRigid.lean#L46)

Theorem

```lean
theorem uf_rigid_cases (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R)
    (xa : P x a) (xb : R x b) (ab : SameRow Q a b)
    (yc : P y c) (yd : R y d) (cd : SameRow Q c d) :
    SameRow Q x y ∨ ∀ z u v, P z u → R z v → SameRow Q u v
```

### [uf_rigid](ReturnUniformRigid.lean#L70)

Theorem

```lean
theorem uf_rigid (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (sep : ¬ SameRow Q x y)
    (xa : P x a) (xb : R x b) (ab : SameRow Q a b)
    (yc : P y c) (yd : R y d) (cd : SameRow Q c d)
    (zu : P z u) (zv : R z v) : SameRow Q u v
```

### [uf_rigid_fixed](ReturnUniformRigid.lean#L78)

Theorem

```lean
theorem uf_rigid_fixed (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (zu : P z u) (move : ¬ SameRow Q z u)
    (xa : P x a) (ax : SameRow Q x a) (yc : P y c) (cy : SameRow Q y c) :
    SameRow Q x y
```

## ReturnUniformRigidPair

### [uf_rigid_unit](ReturnUniformRigidPair.lean#L38)

Theorem

```lean
theorem uf_rigid_unit (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (po : P o o) (ro : R o o)
    (ea : P e a) (eb : R e b) (ab : SameRow Q a b)
    (xu : P x u) (xv : R x v) : SameRow Q u v
```

### [uf_rigid_pair](ReturnUniformRigidPair.lean#L48)

Theorem

```lean
theorem uf_rigid_pair (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) : ∃ V, sc_pair Q P V
```

### [uf_rigid_pair_iff](ReturnUniformRigidPair.lean#L67)

Theorem

```lean
theorem uf_rigid_pair_iff (g : gr_base Q e o M) :
    (∃ V, sc_pair Q P V) ↔ Generation.Parallel Q P ∧ P o o
```

### [uf_rigid_partner](ReturnUniformRigidPair.lean#L72)

Theorem

```lean
theorem uf_rigid_partner (g : gr_base Q e o M) (d : sc_pair Q P U) (k : sc_pair Q P V)
    (xu : U x u) (xv : V x v) : SameRow Q u v
```

## ReturnUniformRigidShift

### [uf_rigid_contact](ReturnUniformRigidShift.lean#L39)

Theorem

```lean
theorem uf_rigid_contact (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (oa : P o a) (oa' : R o a)
    (xb : P x b) (yb : R y b) (xt : Q x t) (yt : Q y t)
    (zu : P z u) (zv : R z v) : SameRow Q u v
```

### [uf_rigid_predecessor](ReturnUniformRigidShift.lean#L53)

Theorem

```lean
theorem uf_rigid_predecessor (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oe : P o e) (to' : P t o) (te : Q t e) (xu : M x u) (xv : P x v) :
    SameRow Q u v
```

### [uf_rigid_alternative](ReturnUniformRigidShift.lean#L63)

Theorem

```lean
theorem uf_rigid_alternative (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oe : P o e) : ex_shift Q e o P ↔ ∃ t, P t o ∧ Q t e
```

### [uf_rigid_shift](ReturnUniformRigidShift.lean#L78)

Theorem

```lean
theorem uf_rigid_shift (g : gr_base Q e o M) (s : ex_shift Q e o N)
    (xu : M x u) (xv : N x v) : SameRow Q u v
```

## ReturnUniformRigidFreeze

### [uf_rigid_freeze](ReturnUniformRigidFreeze.lean#L38)

Theorem

```lean
theorem uf_rigid_freeze (g : gr_base Q e o M) (ra : Radial Q e a) (aa : M a a)
    (s : ex_shift Q e o N) :
    N a a ∧ ∀ x y, N x y → (SameRow Q x y ↔ x=a ∧ y=a)
```

### [uf_rigid_stop_or_grow](ReturnUniformRigidFreeze.lean#L62)

Theorem

```lean
theorem uf_rigid_stop_or_grow (g : gr_base Q e o M) :
    (∃ a, Radial Q e a ∧ ∀ N, ex_shift Q e o N →
      N a a ∧ ∀ x y, N x y → (SameRow Q x y ↔ x=a ∧ y=a)) ∨
    (∀ N, ex_shift Q e o N → gr_return Q e o N)
```

## ReturnUniformNormalize

### [uf_translate](ReturnUniformNormalize.lean#L38)

Theorem

```lean
theorem uf_translate (g : gr_base Q e o M) (na : ¬ Origin Q a) :
    Generation.Parallel Q (IntrinsicSum Q a) ∧ IntrinsicSum Q a o a ∧
    ∀ x y, IntrinsicSum Q a x y → ¬ SameRow Q x y
```

### [uf_calibrated](ReturnUniformNormalize.lean#L53)

Theorem

```lean
theorem uf_calibrated (g : gr_base Q e o M) :
    gr_return Q e o M ↔ ∃ t, IntrinsicSum Q e t o ∧ Q e t
```

### [uf_rebase](ReturnUniformNormalize.lean#L69)

Theorem

```lean
theorem uf_rebase (g : gr_base Q e o M) (ra : Radial Q e a)
    (sum : IntrinsicSum Q a b o) (hit : Q a b) :
    ∃ U V, sc_pair Q U V ∧ U e a ∧ gr_return Q a o (Chain (Reverse V) (Chain M U))
```

### [uf_dichotomy](ReturnUniformNormalize.lean#L78)

Theorem

```lean
theorem uf_dichotomy (g : gr_base Q e o M) :
    (∃ a, Radial Q e a ∧ Q a a) ∨
    (∃ a U V, Radial Q e a ∧ sc_pair Q U V ∧ U e a ∧
      gr_return Q a o (Chain (Reverse V) (Chain M U)))
```

### [uf_clean](ReturnUniformNormalize.lean#L88)

Theorem

```lean
theorem uf_clean (h : gr_return Q e o M) (x : X) : ¬ Q x x
```

### [uf_iff](ReturnUniformNormalize.lean#L93)

Theorem

```lean
theorem uf_iff (g : gr_base Q e o M) :
    (∃ a b N, gr_return Q a b N) ↔ ∀ x, ¬ Q x x
```

### [uf_impossible](ReturnUniformNormalize.lean#L102)

Theorem

```lean
theorem uf_impossible (g : gr_base Q e o M) :
    (¬ ∃ a b N, gr_return Q a b N) ↔ ∃ x, Radial Q e x ∧ Q x x
```

## ReturnUniformDoubleIndex

### [uf_double_index](ReturnUniformDoubleIndex.lean#L41)

Definition

```lean
def uf_double_index (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ i => i+i+1) n
```

### [uf_double_less](ReturnUniformDoubleIndex.lean#L43)

Theorem

```lean
theorem uf_double_less (h : n < m') : uf_double_index n < uf_double_index m'
```

### [uf_double_preimage](ReturnUniformDoubleIndex.lean#L53)

Theorem

```lean
theorem uf_double_preimage (p : Spine Q e f o) (sep : ∀ s t, SameRow Q s t → s=t)
    (d : sc_pair Q U V) (ea : U e a) (ba : V b a) (ee : Plus Q e f e e b)
    (rx : Radial Q e x) (xy : U x y) (ty : V t y) : Plus Q e f x x t
```

### [uf_double_count](ReturnUniformDoubleIndex.lean#L66)

Theorem

```lean
theorem uf_double_count (p : Spine Q e f o) (sep : ∀ s t, SameRow Q s t → s=t)
    (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) (ba : V b a)
    (ee : Plus Q e f e e b) (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    ∃ x, Numeral Q e f (uf_double_index n) x ∧ U x y
```

## ReturnUniformDoubleClock

### [uf_double_push](ReturnUniformDoubleClock.lean#L43)

Theorem

```lean
theorem uf_double_push (g : Bridge Q R G) (sep : ∀ s t, SameRow R s t → s=t)
    (go' : G o O) (gy : G y A) (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    gr_path (Chain (Reverse (ir_push G V)) (Chain (ir_push G M) (ir_push G U))) O n A
```

### [uf_double_clock](ReturnUniformDoubleClock.lean#L58)

Theorem

```lean
theorem uf_double_clock (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b)
    (r : gr_path (Chain (Reverse V) (Chain M U)) o n y)
    (s : gr_path (Chain (Reverse V) (Chain M U)) o m' z) :
    SameRow Q y z ↔ n=m'
```

## ReturnUniformDoubleGrowth

### [uf_double_history](ReturnUniformDoubleGrowth.lean#L40)

Theorem

```lean
theorem uf_double_history (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b)
    (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    gr_past Q (Chain (Reverse V) (Chain M U)) o m' y ↔ n ≤ m'
```

### [uf_double_grows](ReturnUniformDoubleGrowth.lean#L49)

Theorem

```lean
theorem uf_double_grows (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b) :
    let N := Chain (Reverse V) (Chain M U)
    ∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z
```

### [uf_double_bad](ReturnUniformDoubleGrowth.lean#L61)

Theorem

```lean
theorem uf_double_bad (g : gr_return Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ gr_base Q a o N ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∀ i j x y, gr_path N o i x → gr_path N o j y → (SameRow Q x y ↔ i=j)) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T
```

## ReturnUniformNegative

### [uf_negative](ReturnUniformNegative.lean#L42)

Theorem

```lean
theorem uf_negative (h : ex_joint Q e o M) (p : ge_direct_map Q J)
    (j : sc_pair Q J J) (sep : ∀ {a b}, SameRow Q a b → a=b)
    (loop : ge_direct_twist Q J e e) :
    gr_base (ge_direct_twist Q J) e o (Chain J M) ∧
    ¬ ∃ a b N, gr_return (ge_direct_twist Q J) a b N
```

### [uf_negative_closed](ReturnUniformNegative.lean#L94)

Theorem

```lean
theorem uf_negative_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      gr_base Q e o M ∧ Q e e ∧
      (∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ Q y t ∧ ∀ x, S i x → ¬ Q x t) ∧
      ¬ ∃ a b N, gr_return Q a b N
```

## ReturnUniformFlipBase

### [uf_flip_base](ReturnUniformFlipBase.lean#L45)

Theorem

```lean
theorem uf_flip_base (h : ex_joint Q e o M) (p : ge_direct_map Q J)
    (j : sc_pair Q J J) (sep : ∀ {a b}, SameRow Q a b → a=b)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a) :
    gr_base (ge_direct_twist Q J) a o (Chain J (Chain (Reverse V) (Chain M U)))
```

## ReturnUniformFlipStep

### [uf_flip_minus](ReturnUniformFlipStep.lean#L43)

Theorem

```lean
theorem uf_flip_minus (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (rx : Radial Q e x) (xy : J x y) :
    Plus Q e f x y o
```

### [uf_flip_next](ReturnUniformFlipStep.lean#L60)

Theorem

```lean
theorem uf_flip_next (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b) (rx : Radial Q e x) (xz : U x z)
    (next : Chain J (Chain (Reverse V) (Chain M U)) z w) :
    ∃ y t, U y w ∧ Radial Q e y ∧ Plus Q e f x x t ∧ Plus Q e f t y e
```

## ReturnUniformFlipGauge

### [uf_flip_size](ReturnUniformFlipGauge.lean#L42)

Definition

```lean
def uf_flip_size (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun _ i => i+i) n
```

### [uf_flip_positive](ReturnUniformFlipGauge.lean#L44)

Theorem

```lean
theorem uf_flip_positive (n : Nat) : 1 ≤ uf_flip_size n
```

### [uf_flip_less](ReturnUniformFlipGauge.lean#L49)

Theorem

```lean
theorem uf_flip_less (lt : n < m') : uf_flip_size n < uf_flip_size m'
```

### [uf_flip_reverse](ReturnUniformFlipGauge.lean#L58)

Theorem

```lean
theorem uf_flip_reverse (p : Spine Q e f o)
    (xx : Plus Q e f x x t) (tx : Plus Q e f t u e)
    (yy : Plus Q e f y y l) (ly : Plus Q e f l z e)
    (xv : Plus Q e f x v y) (vv : Plus Q e f v v w) : Plus Q e f z w u
```

### [uf_flip_not_both](ReturnUniformFlipGauge.lean#L71)

Theorem

```lean
theorem uf_flip_not_both (p : Spine Q e f o) (anc : Anchor Q e)
    (nv : Numeral Q e f (uf_flip_size n) v) (mw : Numeral Q e f (uf_flip_size m') w)
    (xv : Plus Q e f x v y) (yw : Plus Q e f y w x) : False
```

## ReturnUniformFlipRead

### [uf_flip_read](ReturnUniformFlipRead.lean#L45)

Theorem

```lean
theorem uf_flip_read (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b)
    (r : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o n z) :
    ∃ x t y v, Radial Q e x ∧ U x z ∧ Plus Q e f x x t ∧ Plus Q e f t y e ∧
      Numeral Q e f (uf_flip_size n) v ∧ (Plus Q e f x v y ∨ Plus Q e f y v x)
```

### [uf_flip_clock](ReturnUniformFlipRead.lean#L72)

Theorem

```lean
theorem uf_flip_clock (p : Spine Q e f o) (anc : Anchor Q e) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b)
    (r : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o n z)
    (q : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o m' w)
    (row : SameRow (ge_direct_twist Q J) z w) : n=m'
```

## ReturnUniformFlipHistory

### [uf_flip_fresh](ReturnUniformFlipHistory.lean#L44)

Theorem

```lean
theorem uf_flip_fresh (p : Spine Q e f o) (anc : Anchor Q e) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b) :
    let R := ge_direct_twist Q J
    let N := Chain J (Chain (Reverse V) (Chain M U))
    ∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
      R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t
```

### [uf_flip_trap](ReturnUniformFlipHistory.lean#L79)

Theorem

```lean
theorem uf_flip_trap (st : Start Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) :
    let R := ge_direct_twist Q J
    ∃ a N, gr_base R a o N ∧ R e e ∧
      (∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
        R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t) ∧
      (∃ x, Radial R a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow R x y) ∧
      ¬ ∃ u v T, gr_return R u v T
```

### [uf_flip_closed](ReturnUniformFlipHistory.lean#L101)

Theorem

```lean
theorem uf_flip_closed :
    ∃ (X : Type) (R : X → X → Prop) (a o e : X) (N : X → X → Prop),
      gr_base R a o N ∧ R e e ∧
      (∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
        R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t) ∧
      (∃ x, Radial R a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow R x y) ∧
      ¬ ∃ u v T, gr_return R u v T
```

## ReturnUniformCriterion

### [uf_datum](ReturnUniformCriterion.lean#L35)

Definition

```lean
def uf_datum (Q : X → X → Prop) :=
  (∃ e o M, gr_base Q e o M) ∧ ∀ x, ¬ Q x x
```

### [uf_return](ReturnUniformCriterion.lean#L38)

Theorem

```lean
theorem uf_return : uf_datum Q ↔ ∃ e o M, gr_return Q e o M
```

### [uf_binary](ReturnUniformCriterion.lean#L45)

Theorem

```lean
theorem uf_binary : uf_datum Q ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [uf_relation](ReturnUniformCriterion.lean#L49)

Theorem

```lean
theorem uf_relation : uf_datum Q ↔
    ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ ir_table K
```

### [uf_solution](ReturnUniformCriterion.lean#L57)

Theorem

```lean
theorem uf_solution (g : gr_base Q e o M) (clean : ∀ x, ¬ Q x x) :
    ∃ a N, Radial Q e a ∧ gr_return Q a o N ∧
      let K := Dual Q a true
      Equivalent Q (Links K) ∧ ir_table K ∧ Agree (Seed.Rebuild K) K ∧
      (∀ x y, AxisValue Q a (K x y)) ∧
      (∀ x n, ∃ y, gr_past Q N x (n+1) y ∧ ¬ gr_past Q N x n y) ∧
      ∀ n, fold_record K n (uf_datum Q ∧ gr_return Q a o N ∧
        (∀ (Y : Type) (R : Y → Y → Prop), uf_datum R ↔
          ∃ L : Y → Y → Y → Prop, Equivalent R (Links L) ∧ ir_table L) ∧
        (∀ j P, fold_record K j P ↔ P))
```

## ReturnUniformDegrees

### [uf_degree_power](ReturnUniformDegrees.lean#L36)

Theorem

```lean
theorem uf_degree_power (p : Spine Q e f o) (x : X) (n : Nat) (z : X) :
    Projective.power Q e x n z ↔ Power Q e f x n z
```

### [uf_degrees](ReturnUniformDegrees.lean#L45)

Theorem

```lean
theorem uf_degrees (h : gr_return Q e o M) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      Dual Q e true x x d ∧ Dual Q e false a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3)
```

## ReturnUniformReply

### [uf_reply](ReturnUniformReply.lean#L40)

Definition

```lean
def uf_reply (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (T : Y → Y → Y → Prop), Bridge Q R G ∧ (∀ x y, SameRow R x y → x=y) ∧
    G e E ∧ G o O ∧ FullReply (kp_seed R E O) T ∧
    ir_carry G K T ∧ ir_carry G L (sh_table T)
```

### [uf_test](ReturnUniformReply.lean#L48)

Theorem

```lean
theorem uf_test (h : gr_return Q e o M) :
    uf_reply Q e o K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [uf_equal](ReturnUniformReply.lean#L81)

Theorem

```lean
theorem uf_equal (h : gr_return Q e o M) (j : gr_return Q a b N)
    (r : uf_reply Q e o K L) (s : uf_reply Q a b A B) :
    (Agree K A ↔ a=e) ∧ (a=e → Agree L B)
```

## ReturnUniformSelection

### [uf_powers](ReturnUniformSelection.lean#L41)

Theorem

```lean
theorem uf_powers (h : gr_return Q e o M) (r : uf_reply Q e o K L) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ L a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3)
```

### [uf_exists](ReturnUniformSelection.lean#L54)

Theorem

```lean
theorem uf_exists : uf_datum Q ↔
    ∃ e o M K L, gr_return Q e o M ∧ uf_reply Q e o K L
```

### [uf_links](ReturnUniformSelection.lean#L64)

Theorem

```lean
theorem uf_links (h : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent Q (Links K)
```

### [uf_select](ReturnUniformSelection.lean#L73)

Theorem

```lean
theorem uf_select (h : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B) :
    ((∃ G, Bridge Q R G) ↔
      ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K A) ∧
    ((∃ G, Bridge Q R G) ↔
      ∃ H, Bridge Q R H ∧ H e E ∧ H o O ∧ ir_carry H K A ∧ ir_carry H L B ∧
        ir_carry_ops H Q R e E ∧
        ∀ sign, ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
          ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign))
```

## ReturnUniformMeter

### [uf_meter](ReturnUniformMeter.lean#L39)

Theorem

```lean
theorem uf_meter (h : gr_return Q e o M) (r : uf_reply Q e o K L) (x z : X) :
    ReadS K x x z ↔ z=e
```

### [uf_common](ReturnUniformMeter.lean#L55)

Theorem

```lean
theorem uf_common (h : gr_return Q e o M) (j : gr_return Q a b N)
    (r : uf_reply Q e o K L) (s : uf_reply Q a b A B) (x y : X) :
    (∃ z, ReadS K x x z ∧ ReadS A y y z) ↔ Agree K A ∧ Agree L B
```

### [uf_thin](ReturnUniformMeter.lean#L65)

Theorem

```lean
theorem uf_thin (h : gr_return Q e o M) (r : uf_reply Q e o K L) (thin : Thin Q) :
    WholeComparison K
```

### [uf_metric_closed](ReturnUniformMeter.lean#L75)

Theorem

```lean
theorem uf_metric_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e : X) (F : Nat → X → X → X → Prop),
      uf_datum (Links K) ∧ WholeComparison K ∧
      (∃ t, K e e t ∧ ¬ F 0 e e t ∧ F 0 e e e ∧ ¬ K e e e) ∧
      ∀ n : Nat, Agree (F n.succ) (sh_table (F n)) ∧
        Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n) ∧
        Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
        (∀ x z, ReadS (F n) x x z ↔ z=e) ∧
        ¬ ∃ a b M L, gr_return (Links K) a b M ∧ uf_reply (Links K) a b (F n) L
```

## ReturnUniformSize

### [uf_size_anti](ReturnUniformSize.lean#L40)

Theorem

```lean
theorem uf_size_anti (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (S : Y → Prop) (read : Y → Nat → Prop)
    (stable : ∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) :
    ∃ P : Nat → Prop, ∀ y, S y → ∃ n, P n ↔ ¬ read y n
```

### [uf_size_omit](ReturnUniformSize.lean#L52)

Theorem

```lean
theorem uf_size_omit (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (S : Y → Prop) (read : Y → Nat → Prop)
    (stable : ∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) :
    ¬ ∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n
```

### [uf_size_rows](ReturnUniformSize.lean#L66)

Theorem

```lean
theorem uf_size_rows (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (code : (Nat → Prop) → Y → Prop)
    (unique : ∀ P T u v, code P u → code T v → SameRow R u v → ∀ i, P i ↔ T i) :
    ¬ ∀ P, ∃ y, code P y
```

### [uf_size_closed](ReturnUniformSize.lean#L84)

Theorem

```lean
theorem uf_size_closed :
    ∃ (X : Type) (Q : X → X → Prop),
      uf_datum Q ∧ (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (S : Y → Prop) (read : Y → Nat → Prop),
        (∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) →
        (∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n) →
        ¬ ∃ G, Bridge Q R G
```
