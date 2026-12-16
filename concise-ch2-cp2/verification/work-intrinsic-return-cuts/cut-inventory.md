# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [cut-audit.json](cut-audit.json).

## ReturnCutMask

### [kc_loop](ReturnCutMask.lean#L39)

Theorem

```lean
theorem kc_loop (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) : (∃ x, KernelEdges K x x) ↔ s=false
```

### [kc_mask](ReturnCutMask.lean#L52)

Theorem

```lean
theorem kc_mask (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) (p' : Spine P a b c) (anc' : Anchor P a)
    (ab' : Abelian P a b) (v' : Agree L (Dual P a u'))
    (m : Equivalent (KernelEdges K) (KernelEdges L)) :
    s=u' ∧ Equivalent Q P
```

### [kc_sparse](ReturnCutMask.lean#L76)

Theorem

```lean
theorem kc_sparse (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (v : Agree K (Dual Q e s)) (p' : Spine P a b c) (anc' : Anchor P a)
    (ab' : Abelian P a b) (v' : Agree L (Dual P a u')) :
    Agree K L ↔ Equivalent (KernelEdges K) (KernelEdges L) ∧
      ∃ i j h, ConstantRow K i h ∧ ConstantRow L j h
```

## ReturnCutBlind

### [kc_either](ReturnCutBlind.lean#L38)

Theorem

```lean
theorem kc_either (du : Partners K L e f o) (s : Bool) :
    Agree (if s then K else L) (Dual (KernelEdges K) e s)
```

### [kc_blind](ReturnCutBlind.lean#L49)

Theorem

```lean
theorem kc_blind (du : Partners K L e f o) (dv : Partners A B a b c) (s s' : Bool) :
    let U := if s then K else L
    let V := if s' then A else B
    (Equivalent (KernelEdges U) (KernelEdges V) ∧
      ∃ i j h, ConstantRow U i h ∧ ConstantRow V j h) ↔
      s=s' ∧ e=a ∧ o=c ∧ Agree K A ∧ Agree L B
```

### [kc_member](ReturnCutBlind.lean#L76)

Theorem

```lean
theorem kc_member (du : Partners K L e f o) (dv : Partners A B a b c) (s s' : Bool) :
    Agree (if s then K else L) (if s' then A else B) ↔
      s=s' ∧ e=a ∧ o=c ∧ Agree K A ∧ Agree L B
```

## ReturnCutReciprocal

### [kc_reciprocal](ReturnCutReciprocal.lean#L37)

Theorem

```lean
theorem kc_reciprocal (r : ReturnsAt K e f o) {L : X → X → X → Prop} :
    Partners K L e f o ↔ ∀ x y z, L x y z ↔ ∃ a d,
      IntrinsicSum (Links K) x a o ∧ K a y d ∧
      ((Origin (Links K) d ∧ Origin (Links K) z) ∨ Projective.inverse (Links K) e d z)
```

## ReturnCutProduct

### [kc_product](ReturnCutProduct.lean#L41)

Definition

```lean
def kc_product (K L : X → X → X → Prop) (e o : X) :=
  (∀ x y, ∃ z, L x y z) ∧
  ∀ x y z, L x y z → ∃ a d u, IntrinsicSum (Links K) x a o ∧ K a y d ∧
    Projective.times (Links K) e d z u ∧
    Projective.times (Links K) e u d d ∧ Projective.times (Links K) e u z z
```

### [kc_cancel](ReturnCutProduct.lean#L47)

Theorem

```lean
theorem kc_cancel (p : Spine Q e f o) (d z : X) :
    (∃ u, Projective.times Q e d z u ∧
      Projective.times Q e u d d ∧ Projective.times Q e u z z) ↔
    (Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z
```

### [kc_product_iff](ReturnCutProduct.lean#L76)

Theorem

```lean
theorem kc_product_iff (r : ReturnsAt K e f o) :
    kc_product K L e o ↔ Partners K L e f o
```

## ReturnCutPole

### [kc_pole](ReturnCutPole.lean#L39)

Theorem

```lean
theorem kc_pole (du : Partners K L e f o) (two : Plus (Links K) e f e e t)
    (cell : K e e d) :
    ∃ a z, Plus (Links K) e f e a o ∧ L a e z ∧ Times (Links K) e f d z e ∧
      ∀ n : Nat, (∃ u, Power (Links K) e f t n u ∧ Times (Links K) e f u z e) ↔ n=3
```

## ReturnCutSelection

### [kc_trial](ReturnCutSelection.lean#L43)

Definition

```lean
def kc_trial (K L : X → X → X → Prop) (e f o : X) :=
  SurveyInput (KernelEdges K) K e f o ∧ OrbitReturn (KernelEdges K) K e f o ∧
    kc_product K L e o
```

### [kc_trial_iff](ReturnCutSelection.lean#L47)

Theorem

```lean
theorem kc_trial_iff : kc_trial K L e f o ↔ Partners K L e f o
```

### [kc_select](ReturnCutSelection.lean#L58)

Theorem

```lean
theorem kc_select (st : Start Q e f o) :
    kc_trial (Dual Q e true) (Dual Q e false) e f o ∧
    ∀ K L i j, Equivalent Q (KernelEdges K) → kc_trial K L e i j →
      j=o ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [kc_classify](ReturnCutSelection.lean#L75)

Theorem

```lean
theorem kc_classify :
    kc_trial K L e f o ↔
      Start (KernelEdges K) e f o ∧ Agree K (Dual (KernelEdges K) e true) ∧
        Agree L (Dual (KernelEdges K) e false)
```

### [kc_degrees](ReturnCutSelection.lean#L91)

Theorem

```lean
theorem kc_degrees (g : kc_trial K L e f o) :
    let Q := Links K
    ∃ t a d z, Plus Q e f e e t ∧ Plus Q e f e a o ∧
      K e e d ∧ L a e z ∧ Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3)
```

## ReturnCutInterior

### [kc_interior](ReturnCutInterior.lean#L36)

Theorem

```lean
theorem kc_interior (r : ReturnsAt K e f o) : ∃ x, UnitInterior (Links K) x ∧ x≠o
```

### [kc_inside_neg](ReturnCutInterior.lean#L51)

Theorem

```lean
theorem kc_inside_neg (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) :
    ∃ a, IntrinsicSum (Links K) x a o ∧ UnitInterior (Links K) a
```

## ReturnCutEvery

### [kc_at](ReturnCutEvery.lean#L40)

Theorem

```lean
theorem kc_at (test : kc_trial K L e f o) (nx : x≠o)
    (xa : IntrinsicSum (Links K) x a o) :
    let Q := Links K
    ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
      Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3)
```

## ReturnCutBall

### [kc_ball](ReturnCutBall.lean#L41)

Theorem

```lean
theorem kc_ball (test : kc_trial K L e f o) :
    let Q := Links K
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ L a x z ∧ Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3)
```

### [kc_restricted](ReturnCutBall.lean#L56)

Theorem

```lean
theorem kc_restricted (g : kc_trial K L e f o) (B : X → X → X → Prop) :
    let Q := Links K
    (∀ x y, UnitInterior Q x → UnitInterior Q y →
      (∃ z, B x y z) ∧ ∀ z, B x y z → ∃ a d u, UnitInterior Q a ∧
        IntrinsicSum Q x a o ∧ K a y d ∧ Projective.times Q e d z u ∧
        Projective.times Q e u d d ∧ Projective.times Q e u z z) ↔
    (∀ x y, UnitInterior Q x → UnitInterior Q y → ∀ z, B x y z ↔ L x y z)
```

## ReturnCutCross

### [ct_mixed](ReturnCutCross.lean#L36)

Theorem

```lean
theorem ct_mixed (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b) (st : SquareValue Q e f t)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (tu : NormBelow Q e f t u) (tv : NormBelow Q e f t v)
    (prod : Times Q e f a b w) : NormBelow Q e f t w
```

### [ct_avg](ReturnCutCross.lean#L54)

Theorem

```lean
theorem ct_avg (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) :
    ∃ a u, Plus (Links K) e f a a d ∧ SquareValue (Links K) e f a ∧
      NormBelow (Links K) e f t a ∧ NormBelow (Links K) e f a e ∧
      Times (Links K) e f a a u ∧ NormBelow (Links K) e f t u
```

## ReturnCutMeet

### [ct_meet](ReturnCutMeet.lean#L36)

Theorem

```lean
theorem ct_meet (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (st : SquareValue Q e f t) (nt : ¬ Origin Q t)
    (ta : NormBelow Q e f t a) (ae : NormBelow Q e f a e)
    (tb : NormBelow Q e f t b) (be : NormBelow Q e f b e)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (tu : NormBelow Q e f t u) (tv : NormBelow Q e f t v) :
    ∃ c d, Times Q e f c d t ∧ SquareValue Q e f c ∧ NormBelow Q e f t c ∧
      NormBelow Q e f c e ∧ NormBelow Q e f c a ∧ NormBelow Q e f d a ∧
      NormBelow Q e f c b ∧ NormBelow Q e f d b
```

## ReturnCutBounds

### [kc_lower](ReturnCutBounds.lean#L38)

Definition

```lean
def kc_lower (K : X → X → X → Prop) (e f o x h : X) :=
  ∀ y d a, fr_path K e f o x y d → Plus (Links K) e f a a d →
    NormBelow (Links K) e f h a
```

### [kc_cut](ReturnCutBounds.lean#L44)

Definition

```lean
def kc_cut (K : X → X → X → Prop) (e f o x h : X) :=
  kc_lower K e f o x h ∧ ∀ b, kc_lower K e f o x b → NormBelow (Links K) e f b h
```

### [kc_double](ReturnCutBounds.lean#L47)

Theorem

```lean
theorem kc_double (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (aa : Plus Q e f a a i) (bb : Plus Q e f b b j) :
    NormBelow Q e f i j ↔ NormBelow Q e f a b
```

### [kc_unique](ReturnCutBounds.lean#L62)

Theorem

```lean
theorem kc_unique (r : ReturnsAt K e f o) (ha : kc_cut K e f o x a)
    (hb : kc_cut K e f o x b) : a=b
```

## ReturnCutMean

### [kc_avg](ReturnCutMean.lean#L38)

Theorem

```lean
theorem kc_avg (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) (da : Plus (Links K) e f a a d) :
    SquareValue (Links K) e f a ∧ NormBelow (Links K) e f t a ∧
    NormBelow (Links K) e f a e ∧
    ∃ u, Times (Links K) e f a a u ∧ NormBelow (Links K) e f t u
```

### [kc_interval](ReturnCutMean.lean#L53)

Theorem

```lean
theorem kc_interval (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) :
    SquareValue (Links K) e f h ∧ ¬ Origin (Links K) h ∧
    NormBelow (Links K) e f t h ∧ NormBelow (Links K) e f h e
```

### [kc_dual](ReturnCutMean.lean#L68)

Theorem

```lean
theorem kc_dual (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) (da : Plus (Links K) e f a a d)
    (ak : Times (Links K) e f a k t) : kc_lower K e f o x k
```

## ReturnCutRoot

### [kc_reflect](ReturnCutRoot.lean#L38)

Theorem

```lean
theorem kc_reflect (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) (hk : Times (Links K) e f h k t) :
    kc_lower K e f o x k
```

### [kc_root](ReturnCutRoot.lean#L55)

Theorem

```lean
theorem kc_root (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) :
    Times (Links K) e f h h t ∧ ∃ y, ReadS K o y h ∧ ReadS K y x h
```

### [kc_attain](ReturnCutRoot.lean#L78)

Theorem

```lean
theorem kc_attain (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t) :
    kc_cut K e f o x h ↔
      Times (Links K) e f h h t ∧ ∃ y, ReadS K o y h ∧ ReadS K y x h
```

## ReturnCutDirected

### [kc_directed](ReturnCutDirected.lean#L39)

Theorem

```lean
theorem kc_directed (r : ReturnsAt K e f o) (nx : x≠o)
    (g : fr_path K e f o x y i) (jz : fr_path K e f o x z j) :
    ∃ w k, fr_path K e f o x w k ∧
      NormBelow (Links K) e f k i ∧ NormBelow (Links K) e f k j
```

### [kc_decide](ReturnCutDirected.lean#L57)

Theorem

```lean
theorem kc_decide (r : ReturnsAt K e f o) (x y : X) :
    (∃ d, fr_path K e f o x y d) ∨ (∀ d, ¬ fr_path K e f o x y d)
```

## ReturnCutFinite

### [kc_finite](ReturnCutFinite.lean#L40)

Theorem

```lean
theorem kc_finite (r : ReturnsAt K e f o) (nx : x≠o) (fs : Batch S) :
    ∃ y d, fr_path K e f o x y d ∧
      ∀ z j, S z → fr_path K e f o x z j → NormBelow (Links K) e f d j
```

### [kc_fresh](ReturnCutFinite.lean#L65)

Definition

```lean
def kc_fresh (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, x≠o → ∀ S T : X → Prop, Batch S → Batch T →
    ∃ y d, fr_path K e f o x y d ∧
      (∀ z j, S z → fr_path K e f o x z j → NormBelow (Links K) e f d j) ∧
      ∀ u, T u → ¬ SameRow (Links K) y u
```

### [kc_fresh_iff](ReturnCutFinite.lean#L71)

Theorem

```lean
theorem kc_fresh_iff (r : ReturnsAt K e f o) :
    kc_fresh K e f o ↔ fr_progress K e f o
```

## ReturnCutJoint

### [kc_peak](ReturnCutJoint.lean#L38)

Theorem

```lean
theorem kc_peak (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ h, kc_cut K e f o x h) ↔ ∃ y, fr_peak K e f o x y
```

### [kc_thermal](ReturnCutJoint.lean#L49)

Theorem

```lean
theorem kc_thermal (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ h, kc_cut K e f o x h) ↔ ∃ w, Temperature.Response K e f x 3 2 w
```

### [kc_skew](ReturnCutJoint.lean#L53)

Theorem

```lean
theorem kc_skew (r : ReturnsAt K e f o) :
    kc_fresh K e f o ↔ ∃ i j, Adjoint (Links K) e f i j ∧
      Plus (Links K) e f i j o ∧ ¬ Origin (Links K) i
```

### [kc_joint](ReturnCutJoint.lean#L60)

Theorem

```lean
theorem kc_joint (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h
```

## ReturnCutRecord

### [kc_record](ReturnCutRecord.lean#L43)

Theorem

```lean
theorem kc_record (g : kc_trial K L e f o) (n : Nat) :
    let R := fold_record K n
    let Q := KernelEdges K
    R (kc_trial K L e f o ∧ Start Q e f o ∧ Agree K (Dual Q e true) ∧
      Agree L (Dual Q e false)) ∧
    R (∀ A B i j, Equivalent Q (KernelEdges A) → kc_trial A B e i j →
      j=o ∧ Agree A K ∧ Agree B L) ∧
    R (IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y d, fr_path K e f o x y d ∧ ∀ z j, S z → fr_path K e f o x z j →
        NormBelow (Links K) e f d j) ∧
    R (ir_datum (Links K) ↔ kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [kc_from_base](ReturnCutRecord.lean#L71)

Theorem

```lean
theorem kc_from_base (base : dg_base Q e o) :
    ∃ K L f, Equivalent Q (KernelEdges K) ∧ kc_trial K L e f o ∧ ¬ Agree K L ∧
      (∀ A B i j, Equivalent Q (KernelEdges A) → kc_trial A B e i j →
        j=o ∧ Agree A K ∧ Agree B L) ∧
      ∀ n : Nat, fold_record K n (kc_trial K L e f o ∧
        Agree K (Dual Q e true) ∧ Agree L (Dual Q e false))
```

## ReturnCutCountable

### [kc_countable](ReturnCutCountable.lean#L40)

Theorem

```lean
theorem kc_countable :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ReturnsAt K e f o ∧
      Partners K L e f o ∧ ir_datum (Links K)
```

## ReturnCutModels

### [kc_fixed_model](ReturnCutModels.lean#L42)

Theorem

```lean
theorem kc_fixed_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ x y u v, K x y u → K y x v → u=v) ∧
      (∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧ ¬ ir_datum (Links K)
```

### [kc_gap_model](ReturnCutModels.lean#L60)

Theorem

```lean
theorem kc_gap_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∃ d, ordered_products r.spine d) ∧ kc_fresh K e f o ∧
      (¬ ∃ h, kc_cut K e f o e h) ∧ ¬ ir_datum (Links K)
```

### [kc_full_model](ReturnCutModels.lean#L72)

Theorem

```lean
theorem kc_full_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ kc_trial K L e f o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ ir_datum (Links K) ∧
      kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h
```

## ReturnCutSize

### [kc_omit](ReturnCutSize.lean#L39)

Theorem

```lean
theorem kc_omit (listing : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (read : X → Nat → Bool) :
    ∃ bits : Nat → Bool, ∀ x, ∃ n, read x n ≠ bits n
```

### [kc_small](ReturnCutSize.lean#L57)

Theorem

```lean
theorem kc_small :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧ ir_datum (Links K) ∧
      kc_fresh K e f o ∧ (∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧
      ∀ read : X → Nat → Bool, ∃ bits : Nat → Bool, ∀ x, ∃ n, read x n ≠ bits n
```
