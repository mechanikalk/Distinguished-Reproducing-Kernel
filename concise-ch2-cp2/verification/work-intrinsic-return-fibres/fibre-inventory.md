# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [fibre-audit.json](fibre-audit.json).

## ReturnFibreHeight

### [fr_base](ReturnFibreHeight.lean#L36)

Theorem

```lean
theorem fr_base (r : ReturnsAt K e f o)
    (h : Projective.form (Links K) e true x x a) :
    ReadS K o x u ↔ Times (Links K) e f a u e
```

### [fr_height](ReturnFibreHeight.lean#L43)

Theorem

```lean
theorem fr_height (r : ReturnsAt K e f o)
    (hy : Projective.form (Links K) e true y y b)
    (hx : Projective.form (Links K) e true x x a)
    (oy : ReadS K o y u) (ox : ReadS K o x v)
    (uu : Times (Links K) e f u u v) : Times (Links K) e f b b a
```

## ReturnFibreInterval

### [fr_interval](ReturnFibreInterval.lean#L38)

Theorem

```lean
theorem fr_interval (r : ReturnsAt K e f o) (g : ReadS K x y a) :
    SquareValue (Links K) e f a ∧ NormBelow (Links K) e f a e
```

### [fr_read](ReturnFibreInterval.lean#L45)

Theorem

```lean
theorem fr_read (r : ReturnsAt K e f o) (x y : X) :
    ∃ a, ReadS K x y a ∧ ∀ b, ReadS K x y b → b=a
```

### [fr_live](ReturnFibreInterval.lean#L55)

Theorem

```lean
theorem fr_live (r : ReturnsAt K e f o) (ox : ReadS K o x t) :
    ¬ Origin (Links K) t
```

### [fr_bounds](ReturnFibreInterval.lean#L63)

Theorem

```lean
theorem fr_bounds (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sh : SquareValue Q e f h)
    (he : NormBelow Q e f h e) (th : NormBelow Q e f t h)
    (at' : Times Q e f a t e) (hk : Times Q e f h k t) :
    ∃ b, Times Q e f b h e ∧ Times Q e f a k b ∧
      NormBelow Q e f e b ∧ NormBelow Q e f b a
```

### [fr_radius](ReturnFibreInterval.lean#L82)

Theorem

```lean
theorem fr_radius (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) (xf : Adjoint Q e f x z) (xz : Times Q e f x z n)
    (sm : SquareValue Q e f m) (mn : NormBelow Q e f m n) :
    ∃ a u l k, Adjoint Q e f a u ∧ Times Q e f a z m ∧ Times Q e f a u l ∧
      SquareValue Q e f k ∧ Plus Q e f l k m
```

## ReturnFibreBuild

### [fr_second](ReturnFibreBuild.lean#L36)

Theorem

```lean
theorem fr_second (r : ReturnsAt K e f o)
    (hx : Projective.form (Links K) e true x x a)
    (hy : Projective.form (Links K) e true y y b)
    (yx : Projective.form (Links K) e true y x b)
    (ak : Times (Links K) e f a k b) : ReadS K y x k
```

### [fr_radial](ReturnFibreBuild.lean#L62)

Theorem

```lean
theorem fr_radial (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (ox : ReadS K o x t)
    (sh : SquareValue (Links K) e f h) (he : NormBelow (Links K) e f h e)
    (th : NormBelow (Links K) e f t h) (hk : Times (Links K) e f h k t) :
    ∃ y, ReadS K o y h ∧ ReadS K y x k
```

## ReturnFibreRealize

### [fr_move](ReturnFibreRealize.lean#L35)

Theorem

```lean
theorem fr_move (r : ReturnsAt K e f o) (m : Transport K D) (xu : D x u) (yv : D y v) :
    ReadS K x y a ↔ ReadS K u v a
```

### [fr_realize](ReturnFibreRealize.lean#L44)

Theorem

```lean
theorem fr_realize (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (sh : SquareValue (Links K) e f h) (he : NormBelow (Links K) e f h e)
    (th : NormBelow (Links K) e f t h) (hk : Times (Links K) e f h k t) :
    ∃ y, ReadS K o y h ∧ ReadS K y x k
```

### [fr_range](ReturnFibreRealize.lean#L60)

Theorem

```lean
theorem fr_range (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (hk : Times (Links K) e f h k t) :
    (∃ y, ReadS K o y h ∧ ReadS K y x k) ↔
    SquareValue (Links K) e f h ∧ NormBelow (Links K) e f h e ∧ NormBelow (Links K) e f t h
```

## ReturnFibreMean

### [fr_difference](ReturnFibreMean.lean#L38)

Theorem

```lean
theorem fr_difference (p : Spine Q e f o) (ab : Abelian Q e f)
    (bc : Times Q e f b c a) (ht : Plus Q e f h t b) (ct : Plus Q e f c t h)
    (hh : Times Q e f h h x) (tt : Times Q e f t t y) :
    Plus Q e f a y x
```

### [fr_means](ReturnFibreMean.lean#L57)

Theorem

```lean
theorem fr_means (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c)
    (nb : ¬ Origin Q b) (nc : ¬ Origin Q c)
    (bc : Times Q e f b c a) (bd : Plus Q e f b c d)
    (dbl : Plus Q e f h h d) :
    SquareValue Q e f h ∧ ¬ Origin Q h ∧
      ∃ k, SquareValue Q e f k ∧ ¬ Origin Q k ∧ Times Q e f h k a
```

### [fr_better](ReturnFibreMean.lean#L82)

Theorem

```lean
theorem fr_better (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c)
    (nb : ¬ Origin Q b) (nc : ¬ Origin Q c)
    (bc : Times Q e f b c a) (bd : Plus Q e f b c d) (ne : b≠c) :
    ∃ h k j, SquareValue Q e f h ∧ SquareValue Q e f k ∧ Times Q e f h k a ∧
      Plus Q e f h k j ∧ NormBelow Q e f j d ∧ j≠d ∧ Plus Q e f h h d
```

## ReturnFibreLeast

### [fr_gap](ReturnFibreLeast.lean#L38)

Theorem

```lean
theorem fr_gap (p : Spine Q e f o) (ab : Abelian Q e f)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j)
    (ct : Plus Q e f c t b) (jj : Times Q e f j j x)
    (tt : Times Q e f t t y) (dd : Times Q e f d d z) :
    Plus Q e f x y z
```

### [fr_least](ReturnFibreLeast.lean#L59)

Theorem

```lean
theorem fr_least (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c) (sh : SquareValue Q e f h)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j) :
    NormBelow Q e f j d
```

### [fr_least_eq](ReturnFibreLeast.lean#L74)

Theorem

```lean
theorem fr_least_eq (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sh : SquareValue Q e f h)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j) :
    j = d ↔ b = h ∧ c = h
```

## ReturnFibreImprove

### [fr_path](ReturnFibreImprove.lean#L37)

Definition

```lean
def fr_path (K : X → X → X → Prop) (e f o x y d : X) :=
  ∃ t b c, ReadS K o x t ∧ ReadS K o y b ∧ ReadS K y x c ∧
    Times (Links K) e f b c t ∧ Plus (Links K) e f b c d
```

### [fr_min](ReturnFibreImprove.lean#L43)

Definition

```lean
def fr_min (K : X → X → X → Prop) (e f o x y : X) :=
  ∃ d, fr_path K e f o x y d ∧
    ∀ z j, fr_path K e f o x z j → NormBelow (Links K) e f j d → j=d
```

### [fr_half](ReturnFibreImprove.lean#L47)

Theorem

```lean
theorem fr_half (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (bc : Plus Q e f b c d) (hh : Plus Q e f h h d) (ra : Radial Q e a) :
    (NormBelow Q e f b a → NormBelow Q e f c a → NormBelow Q e f h a) ∧
    (NormBelow Q e f a b → NormBelow Q e f a c → NormBelow Q e f a h)
```

### [fr_improve](ReturnFibreImprove.lean#L67)

Theorem

```lean
theorem fr_improve (r : ReturnsAt K e f o) (nx : x≠o)
    (ox : ReadS K o x t) (oy : ReadS K o y b) (yx : ReadS K y x c)
    (bc : Times (Links K) e f b c t) (sum : Plus (Links K) e f b c d) (ne : b≠c) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d
```

## ReturnFibreOptimum

### [fr_global](ReturnFibreOptimum.lean#L36)

Theorem

```lean
theorem fr_global (r : ReturnsAt K e f o)
    (ox : ReadS K o x t) (hh : Times (Links K) e f h h t)
    (dbl : Plus (Links K) e f h h j) (sh : SquareValue (Links K) e f h)
    (g : fr_path K e f o x y d) :
    NormBelow (Links K) e f j d ∧ (j=d → ReadS K o y h ∧ ReadS K y x h)
```

### [fr_optimum](ReturnFibreOptimum.lean#L54)

Theorem

```lean
theorem fr_optimum (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t) :
    fr_min K e f o x y ↔
      ∃ h, ReadS K o y h ∧ ReadS K y x h ∧ Times (Links K) e f h h t
```

### [fr_from_leg](ReturnFibreOptimum.lean#L74)

Theorem

```lean
theorem fr_from_leg (r : ReturnsAt K e f o) (nx : x≠o) (leg : ca_leg K o x y u) :
    fr_min K e f o x y
```

### [fr_thermal](ReturnFibreOptimum.lean#L91)

Theorem

```lean
theorem fr_thermal (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ y, fr_min K e f o x y) ↔ ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnFibreDescent

### [fr_start](ReturnFibreDescent.lean#L35)

Theorem

```lean
theorem fr_start (r : ReturnsAt K e f o) (x : X) : ∃ d, fr_path K e f o x o d
```

### [fr_bounded](ReturnFibreDescent.lean#L44)

Theorem

```lean
theorem fr_bounded (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (tt : Plus (Links K) e f t t i) (ee : Plus (Links K) e f e e j)
    (g : fr_path K e f o x y d) :
    NormBelow (Links K) e f i d ∧ NormBelow (Links K) e f d j
```

### [fr_single](ReturnFibreDescent.lean#L59)

Theorem

```lean
theorem fr_single (r : ReturnsAt K e f o) (h : fr_path K e f o x y d)
    (g : fr_path K e f o x y j) : d=j
```

### [fr_step](ReturnFibreDescent.lean#L70)

Theorem

```lean
theorem fr_step (r : ReturnsAt K e f o) (nx : x≠o)
    (gap : ∀ w, ¬ Temperature.Response K e f x 3 2 w)
    (g : fr_path K e f o x y d) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d
```

## ReturnFibreEscape

### [fr_escape](ReturnFibreEscape.lean#L37)

Theorem

```lean
theorem fr_escape (r : ReturnsAt K e f o) (nx : x≠o)
    (gap : ∀ w, ¬ Temperature.Response K e f x 3 2 w)
    {S : X → Prop} (fs : Batch S) (g : fr_path K e f o x y d) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d ∧
      ∀ u, S u → ¬ SameRow (Links K) z u
```

## ReturnFibreScore

### [fr_minimum](ReturnFibreScore.lean#L37)

Theorem

```lean
theorem fr_minimum (r : ReturnsAt K e f o) (nx : x≠o)
    (best : fr_min K e f o x y) (h : fr_path K e f o x y d)
    (g : fr_path K e f o x z j) : NormBelow (Links K) e f d j
```

### [fr_keep](ReturnFibreScore.lean#L49)

Theorem

```lean
theorem fr_keep (r : ReturnsAt K e f o) (best : fr_min K e f o x y)
    (h : fr_path K e f o x y d) (g : fr_path K e f o x z j)
    (le : NormBelow (Links K) e f j d) : fr_min K e f o x z
```

### [fr_progress](ReturnFibreScore.lean#L59)

Definition

```lean
def fr_progress (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, x≠o → ∀ y d, fr_path K e f o x y d → ∀ S : X → Prop, Batch S →
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧
      ∀ u, S u → ¬ SameRow (Links K) z u
```

## ReturnFibreCount

### [fr_offset](ReturnFibreCount.lean#L40)

Theorem

```lean
theorem fr_offset (r : ReturnsAt K e f o)
    (hy : Projective.form (Links K) e true y y b)
    (hx : Projective.form (Links K) e true x x a)
    (hu : Projective.form (Links K) e true y x u)
    (fu : Adjoint (Links K) e f u u) (oy : ReadS K o y s) (yx : ReadS K y x s) :
    Times (Links K) e f u u a
```

### [fr_no_minus](ReturnFibreCount.lean#L64)

Theorem

```lean
theorem fr_no_minus (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (gy : Grid Q e f a c y) (fa : Adjoint Q e f a a)
    (ea : Plus Q e f e a u) (hy : Projective.form Q e true y y b) :
    ¬ Plus Q e f u b o
```

### [fr_at_unit](ReturnFibreCount.lean#L93)

Theorem

```lean
theorem fr_at_unit (r : ReturnsAt K e f o) (oy : ReadS K o y s) (ye : ReadS K y e s)
    (ss : Times (Links K) e f s s t) (ot : ReadS K o e t) :
    (∃ u v a b, K u v a ∧ K v u b ∧ a≠b) ∨ ∃ l, ca_leg K o e y l
```

## ReturnFibreCountMany

### [fr_three](ReturnFibreCountMany.lean#L38)

Theorem

```lean
theorem fr_three (r : ReturnsAt K e f o) (ot : ReadS K o e t)
    (h1 : ∃ s, ReadS K o x s ∧ ReadS K x e s ∧ Times (Links K) e f s s t)
    (h2 : ∃ s, ReadS K o y s ∧ ReadS K y e s ∧ Times (Links K) e f s s t)
    (h3 : ∃ s, ReadS K o z s ∧ ReadS K z e s ∧ Times (Links K) e f s s t)
    (xy : x≠y) (yz : y≠z) (zx : z≠x) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b
```

### [fr_many](ReturnFibreCountMany.lean#L59)

Theorem

```lean
theorem fr_many (r : ReturnsAt K e f o)
    (h : ∀ S : X → Prop, Batch S → ∃ y s, ReadS K o y s ∧ ReadS K y e s ∧
      (∀ z, S z → ¬ SameRow (Links K) y z) ∧ Times (Links K) e f s s t)
    (ot : ReadS K o e t) : ∃ u v a b, K u v a ∧ K v u b ∧ a≠b
```

## ReturnFibreAxis

### [fr_axis_fixed](ReturnFibreAxis.lean#L38)

Theorem

```lean
theorem fr_axis_fixed (r : ReturnsAt K e f o) (rx : Radial (Links K) e x) :
    (∃ u v a b, K u v a ∧ K v u b ∧ a≠b) ∨ Adjoint (Links K) e f x x
```

### [fr_axis_first](ReturnFibreAxis.lean#L47)

Theorem

```lean
theorem fr_axis_first (p : Spine Q e f o)
    (rx : Radial Q e x) (nx : ¬ Origin Q x)
    (gy : Grid Q e f a c y) (gz : Grid Q e f b d z)
    (uy : Projective.form Q e true y x u) (uz : Projective.form Q e true z x u) :
    a=b
```

### [fr_axis_two](ReturnFibreAxis.lean#L71)

Theorem

```lean
theorem fr_axis_two (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (hy : Projective.form (Links K) e true y y b)
    (uy : Projective.form (Links K) e true y x u) :
    ∃ w, ∀ z, Projective.form (Links K) e true z z b →
      Projective.form (Links K) e true z x u →
      (∃ i j a d, K i j a ∧ K j i d ∧ a≠d) ∨
        SameRow (Links K) z y ∨ SameRow (Links K) z w
```

### [fr_axis_many](ReturnFibreAxis.lean#L112)

Theorem

```lean
theorem fr_axis_many (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (ot : ReadS K o x t)
    (h : ∀ S : X → Prop, Batch S → ∃ y s, ReadS K o y s ∧ ReadS K y x s ∧
      (∀ z, S z → ¬ SameRow (Links K) y z) ∧ Times (Links K) e f s s t) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b
```

## ReturnFibreSeed

### [fr_seed](ReturnFibreSeed.lean#L37)

Theorem

```lean
theorem fr_seed (r : ReturnsAt K e f o) :
    ∃ x, Radial (Links K) e x ∧ ¬ Origin (Links K) x ∧
      ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnFibrePhase

### [fr_phase](ReturnFibrePhase.lean#L39)

Theorem

```lean
theorem fr_phase (p : Spine Q e f o) (ab : Abelian Q e f)
    (at' : Adjoint Q e f a t) (ne : a≠t) (fc : Adjoint Q e f c c) :
    ∃ v, UnitFactor Q e f v ∧
      ∃ k l, Plus Q e f a c k ∧ Plus Q e f t c l ∧ Times Q e f v l k
```

### [fr_phase_inj](ReturnFibrePhase.lean#L64)

Theorem

```lean
theorem fr_phase_inj (p : Spine Q e f o)
    (at' : Adjoint Q e f a t) (ne : a≠t)
    (fc : Adjoint Q e f c c) (fd : Adjoint Q e f d d)
    (vc : ∃ k l, Plus Q e f a c k ∧ Plus Q e f t c l ∧ Times Q e f v l k)
    (vd : ∃ k l, Plus Q e f a d k ∧ Plus Q e f t d l ∧ Times Q e f v l k) :
    c=d
```

## ReturnFibreInfinite

### [fr_infinite](ReturnFibreInfinite.lean#L36)

Theorem

```lean
theorem fr_infinite (r : ReturnsAt K e f o) (at' : Adjoint (Links K) e f a t)
    (ne : a≠t) {U : X → Prop} (fin : FiniteSites U)
    (unit : ∀ u, U u → UnitFactor (Links K) e f u) :
    ∃ v, UnitFactor (Links K) e f v ∧ ¬ U v
```

## ReturnFibreRotate

### [fr_rotate](ReturnFibreRotate.lean#L37)

Theorem

```lean
theorem fr_rotate (r : ReturnsAt K e f o) (asym : ∃ x y s t, K x y s ∧ K y x t ∧ s≠t)
    (ra : Radial (Links K) e a) (sk : SquareValue (Links K) e f k)
    (nk : ¬ Origin (Links K) k) {S : X → Prop} (batch : Batch S) :
    ∃ y c d, Grid (Links K) e f a c y ∧ Adjoint (Links K) e f c d ∧
      Times (Links K) e f c d k ∧ (∀ z, S z → ¬ SameRow (Links K) y z)
```

### [fr_burst](ReturnFibreRotate.lean#L60)

Theorem

```lean
theorem fr_burst (r : ReturnsAt K e f o) (asym : ∃ x y s t, K x y s ∧ K y x t ∧ s≠t)
    (heat : ∃ w, Temperature.Response K e f x 3 2 w) (nx : ¬ Origin (Links K) x)
    {S : X → Prop} (fs : Batch S) :
    ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```

## ReturnFibreSustain

### [fr_sustain](ReturnFibreSustain.lean#L38)

Theorem

```lean
theorem fr_sustain (r : ReturnsAt K e f o) (asym : ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) :
    fr_progress K e f o
```

## ReturnFibreJoint

### [fr_joint](ReturnFibreJoint.lean#L37)

Theorem

```lean
theorem fr_joint (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔
      (∀ x, x≠o → ∃ y, fr_min K e f o x y) ∧
      ∃ x y z, fr_min K e f o e x ∧ fr_min K e f o e y ∧
        fr_min K e f o e z ∧ x≠y ∧ y≠z ∧ z≠x
```

### [fr_grow](ReturnFibreJoint.lean#L72)

Theorem

```lean
theorem fr_grow (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y, fr_min K e f o x y ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```

## ReturnFibreQuad

### [fr_split](ReturnFibreQuad.lean#L38)

Definition

```lean
def fr_split (K : X → X → X → Prop) (e f o x y j : X) :=
  ∃ u w v m, ReadQ K o x u ∧ ReadQ K o y w ∧ ReadQ K y x v ∧
    Times (Links K) e f w v m ∧ Plus (Links K) e f w v j ∧ Plus (Links K) e f u m j
```

### [fr_peak](ReturnFibreQuad.lean#L43)

Definition

```lean
def fr_peak (K : X → X → X → Prop) (e f o x y : X) :=
  ∃ j, fr_split K e f o x y j ∧
    ∀ z k, fr_split K e f o x z k → NormBelow (Links K) e f j k → k=j
```

### [fr_quadratic](ReturnFibreQuad.lean#L49)

Theorem

```lean
theorem fr_quadratic (p : Spine Q e f o)
    (tu : Plus Q e f t u e) (bw : Plus Q e f b w e) (cv : Plus Q e f c v e)
    (wv : Times Q e f w v m) (sum : Plus Q e f w v j) :
    Times Q e f b c t ↔ Plus Q e f u m j
```

### [fr_split_path](ReturnFibreQuad.lean#L72)

Theorem

```lean
theorem fr_split_path (r : ReturnsAt K e f o) (ee : Plus (Links K) e f e e h)
    (g : fr_split K e f o x y j) :
    ∃ d, fr_path K e f o x y d ∧ Plus (Links K) e f d j h
```

### [fr_path_split](ReturnFibreQuad.lean#L91)

Theorem

```lean
theorem fr_path_split (r : ReturnsAt K e f o) (ee : Plus (Links K) e f e e h)
    (g : fr_path K e f o x y d) :
    ∃ j, fr_split K e f o x y j ∧ Plus (Links K) e f d j h
```

### [fr_reverse](ReturnFibreQuad.lean#L112)

Theorem

```lean
theorem fr_reverse (p : Spine Q e f o)
    (dj : Plus Q e f d j h) (lk : Plus Q e f l k h) :
    NormBelow Q e f j k ↔ NormBelow Q e f l d
```

### [fr_peak_iff](ReturnFibreQuad.lean#L124)

Theorem

```lean
theorem fr_peak_iff (r : ReturnsAt K e f o) :
    fr_peak K e f o x y ↔ fr_min K e f o x y
```

## ReturnFibreBatch

### [fr_next](ReturnFibreBatch.lean#L38)

Definition

```lean
def fr_next (K : X → X → X → Prop) (e f o : X) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧
  ∃ F : X → X → Prop,
    (∀ x, S x → x≠o → ∃ y, F x y) ∧
    (∀ x y, F x y → S x ∧ x≠o ∧ T y ∧ fr_min K e f o x y ∧
      ∀ z, Growth.Step K S z → ¬ SameRow (Links K) y z) ∧
    (∀ x u y v, F x y → F u v → SameRow (Links K) y v → x=u) ∧
    ∃ y, T y ∧ ∀ z, Growth.Step K S z → ¬ SameRow (Links K) y z
```

### [fr_batch](ReturnFibreBatch.lean#L49)

Theorem

```lean
theorem fr_batch (r : ReturnsAt K e f o) (h : ca_sentence K) {S : X → Prop}
    (fs : Batch S) (live : ∃ x, S x) : ∃ T, fr_next K e f o S T
```

## ReturnFibreSimultaneous

### [fr_next_iff](ReturnFibreSimultaneous.lean#L38)

Theorem

```lean
theorem fr_next_iff (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T
```

### [fr_quadrance](ReturnFibreSimultaneous.lean#L52)

Theorem

```lean
theorem fr_quadrance (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y, fr_peak K e f o x y ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```

### [fr_local](ReturnFibreSimultaneous.lean#L63)

Theorem

```lean
theorem fr_local (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ a b, ∃ y, fr_peak K e f o x y ∧ y≠a ∧ y≠b
```

## ReturnFibreProgress

### [fr_progress_iff](ReturnFibreProgress.lean#L40)

Theorem

```lean
theorem fr_progress_iff (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔ ∃ x y a b, K x y a ∧ K y x b ∧ a≠b
```

### [fr_nonloss](ReturnFibreProgress.lean#L58)

Theorem

```lean
theorem fr_nonloss (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔
      ∀ x, x≠o → ∀ y j, fr_split K e f o x y j → ∀ S : X → Prop, Batch S →
        ∃ z k, fr_split K e f o x z k ∧ NormBelow (Links K) e f j k ∧
          ∀ u, S u → ¬ SameRow (Links K) z u
```

### [fr_decompose](ReturnFibreProgress.lean#L79)

Theorem

```lean
theorem fr_decompose (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ fr_progress K e f o ∧ ∀ x, x≠o → ∃ y, fr_peak K e f o x y
```

## ReturnFibreInvariant

### [fr_transfer](ReturnFibreInvariant.lean#L39)

Theorem

```lean
theorem fr_transfer (r : ReturnsAt K e f o) (s : ReturnsAt L e b o)
    (eq : Agree K L) (nx : x≠o) :
    fr_peak K e f o x y ↔ fr_peak L e b o x y
```

### [fr_invariant](ReturnFibreInvariant.lean#L57)

Theorem

```lean
theorem fr_invariant (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ ∃ b, ReturnsAt L e b o ∧
      (fr_progress K e f o ↔ fr_progress L e b o) ∧
      ∀ x y, x≠o → (fr_peak K e f o x y ↔ fr_peak L e b o x y)
```

### [fr_marked](ReturnFibreInvariant.lean#L73)

Theorem

```lean
theorem fr_marked :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔
      dg_base Q e o ∧ ∃ f, Start Q e f o ∧
        ∀ x, x≠o → ∀ a b, ∃ y, fr_peak (Dual Q e true) e f o x y ∧ y≠a ∧ y≠b
```

## ReturnFibreSkew

### [fr_skew](ReturnFibreSkew.lean#L36)

Theorem

```lean
theorem fr_skew (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔ ∃ i j, Adjoint (Links K) e f i j ∧
      Plus (Links K) e f i j o ∧ ¬ Origin (Links K) i
```

### [fr_scale](ReturnFibreSkew.lean#L52)

Theorem

```lean
theorem fr_scale (r : ReturnsAt K e f o) (prod : ∃ d, ordered_products r.spine d)
    (nx : x≠o) (opt : fr_peak K e f o x y)
    (hx : Projective.form (Links K) e true x x c) :
    ∃ i j, Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧ Times (Links K) e f i j c
```

### [fr_normal](ReturnFibreSkew.lean#L71)

Theorem

```lean
theorem fr_normal (r : ReturnsAt K e f o) :
    let Q := Links K
    (∃ d, ordered_products r.spine d) ↔
      ∃ i j c x y, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o ∧ fr_peak K e f o x y
```

## ReturnFibreMatch

### [fr_match](ReturnFibreMatch.lean#L36)

Theorem

```lean
theorem fr_match (r : ReturnsAt K e f o) :
    let Q := Links K
    fr_progress K e f o ↔
      ∃ i j c x, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o
```

## ReturnFibreRecord

### [fr_record](ReturnFibreRecord.lean#L37)

Theorem

```lean
theorem fr_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    R (ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (fr_progress K e f o ↔ ∃ i j, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ ¬ Origin Q i) ∧
    R ((∃ d, ordered_products r.spine d) ↔ ∃ i j c x y, Adjoint Q e f i j ∧
      Plus Q e f i j o ∧ Times Q e f i j c ∧ Projective.form Q e true x x c ∧
      x≠o ∧ fr_peak K e f o x y) ∧
    R (ir_datum Q ↔ fr_progress K e f o ∧ ∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
    R (ir_datum Q ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [fr_solution](ReturnFibreRecord.lean#L57)

Theorem

```lean
theorem fr_solution (h : Thin (Links K) ∧ ir_table K) :
    ∃ e f o, ∀ n, fold_record K n
      (ReturnsAt K e f o ∧ Partners K (Dual (Links K) e false) e f o ∧
       IntrinsicChart K e f o ∧ PointLogic K ∧ ir_datum (Links K) ∧
       fr_progress K e f o ∧ (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
       (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T) ∧
       (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P))
```

## ReturnFibreModels

### [fr_missing](ReturnFibreModels.lean#L39)

Theorem

```lean
theorem fr_missing :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∃ d, ordered_products r.spine d) ∧ fr_progress K e f o ∧
      (¬ ∃ y, fr_peak K e f o e y) ∧ ¬ ir_datum (Links K) ∧
      (∃ d, fr_path K e f o e o d) ∧
      ∀ y d, fr_path K e f o e y d → ∀ S : X → Prop, Batch S →
        ∃ z j, fr_path K e f o e z j ∧ NormBelow (Links K) e f j d ∧ j≠d ∧
          ∀ u, S u → ¬ SameRow (Links K) z u
```

### [fr_frozen](ReturnFibreModels.lean#L58)

Theorem

```lean
theorem fr_frozen :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧ ¬ fr_progress K e f o ∧
      (∃ x y, fr_peak K e f o e x ∧ fr_peak K e f o e y ∧ ¬ SameRow (Links K) x y ∧
        ∀ z, fr_peak K e f o e z → SameRow (Links K) z x ∨ SameRow (Links K) z y) ∧
      ¬ ir_datum (Links K)
```

### [fr_example](ReturnFibreModels.lean#L83)

Theorem

```lean
theorem fr_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      fr_progress K e f o ∧ (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T
```

## ReturnFibreTwist

### [fr_twist](ReturnFibreTwist.lean#L36)

Theorem

```lean
theorem fr_twist :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      (∀ a, dg_uniform K a ↔ a=e) ∧ History.Continues K e f o ∧
      fr_progress K e f o ∧ (¬ ∃ d, ordered_products r.spine d) ∧
      (∃ x, x≠o ∧ ∃ y, fr_peak K e f o x y) ∧
      (∃ i j c x, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o ∧ ¬ ∃ y, fr_peak K e f o x y) ∧
      ¬ ir_datum Q
```
