# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [calibration-audit.json](calibration-audit.json).

## ReturnCalMetric

### [ca_leg](ReturnCalMetric.lean#L40)

Definition

```lean
def ca_leg (K : X → X → X → Prop) (o x y t : X) :=
  K y x t ∧ K y y t ∧ ∃ s, ReadS K o y s ∧ ReadS K y x s
```

### [ca_height](ReturnCalMetric.lean#L44)

Theorem

```lean
theorem ca_height (p : Spine Q e f o) (anc : Anchor Q e)
    (h : Projective.form Q e true x x a) : SquareValue Q e f a
```

### [ca_fraction](ReturnCalMetric.lean#L52)

Theorem

```lean
theorem ca_fraction (p : Spine Q e f o) (ab : Abelian Q e f)
    (ba : Times Q e f b a z) (zi : Times Q e f z i e) (ci : Times Q e f c i s) :
    Times Q e f b s e ↔ c=a
```

### [ca_numerator](ReturnCalMetric.lean#L69)

Theorem

```lean
theorem ca_numerator (r : ReturnsAt K e f o) (yx : K y x t) (yy : K y y t)
    (h : Projective.form (Links K) e true y y b)
    (v : Projective.form (Links K) e true y x u)
    (star : Projective.star (Links K) e u w)
    (prod : Projective.times (Links K) e u w c) :
    Times (Links K) e f b b c
```

## ReturnCalBalance

### [ca_balance](ReturnCalBalance.lean#L36)

Theorem

```lean
theorem ca_balance (r : ReturnsAt K e f o) (yx : K y x t) (yy : K y y t)
    (hx : Projective.form (Links K) e true x x a)
    (hy : Projective.form (Links K) e true y y b) :
    ca_leg K o x y t ↔ Times (Links K) e f b b a
```

### [ca_heat](ReturnCalBalance.lean#L64)

Theorem

```lean
theorem ca_heat (r : ReturnsAt K e f o) (leg : ca_leg K o x y t) :
    ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnCalLabel

### [ca_square](ReturnCalLabel.lean#L36)

Theorem

```lean
theorem ca_square (r : ReturnsAt K e f o) (xx : K x x d)
    (yx : K y x t) (yy : K y y t) :
    ca_leg K o x y t ↔ Times (Links K) e f t t d
```

### [ca_cells](ReturnCalLabel.lean#L50)

Theorem

```lean
theorem ca_cells (r : ReturnsAt K e f o) (xx : K x x d) :
    ca_leg K o x y t ↔ K y x t ∧ K y y t ∧ ∃ u, K t t u ∧ K d e u
```

### [ca_unique](ReturnCalLabel.lean#L60)

Theorem

```lean
theorem ca_unique (r : ReturnsAt K e f o) (a : ca_leg K o x y t)
    (b : ca_leg K o x z u) : t=u
```

### [ca_carry](ReturnCalLabel.lean#L66)

Theorem

```lean
theorem ca_carry (r : ReturnsAt K e f o) (m : Transport K D) (dx : D x u) (dy : D y v) :
    ca_leg K o x y t ↔ ca_leg K o u v t
```

## ReturnCalRadius

### [ca_factor](ReturnCalRadius.lean#L38)

Theorem

```lean
theorem ca_factor (p : Spine Q e f o) (en : Plus Q e f e n h)
    (em : Plus Q e f e m b) (bb : Times Q e f b b h)
    (eb : Plus Q e f e b s) : Times Q e f m s n
```

### [ca_radius](ReturnCalRadius.lean#L52)

Theorem

```lean
theorem ca_radius (p : Spine Q e f o) (ab : Abelian Q e f)
    (en : Plus Q e f e n h) (em : Plus Q e f e m b) (bb : Times Q e f b b h)
    (sm : SquareValue Q e f m) (sb : SquareValue Q e f b)
    (nx : ¬ Origin Q x) (xf : Adjoint Q e f x z) (xz : Times Q e f x z n) :
    ∃ a u l k, Adjoint Q e f a u ∧ Times Q e f a z m ∧ Times Q e f a u l ∧
      SquareValue Q e f k ∧ ¬ Origin Q k ∧ Plus Q e f l k m
```

## ReturnCalFamily

### [ca_family](ReturnCalFamily.lean#L38)

Theorem

```lean
theorem ca_family (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (heat : ∃ w, Temperature.Response K e f x 3 2 w) :
    let Q := Links K
    ∃ a k t, Radial Q e a ∧ SquareValue Q e f k ∧ ¬ Origin Q k ∧
      ∀ y c d, Grid Q e f a c y → Adjoint Q e f c d → Times Q e f c d k →
        ca_leg K o x y t
```

## ReturnCalPoint

### [ca_point](ReturnCalPoint.lean#L35)

Theorem

```lean
theorem ca_point (r : ReturnsAt K e f o) (x : X) :
    (∃ y t, ca_leg K o x y t) ↔ ∃ w, Temperature.Response K e f x 3 2 w
```

### [ca_axial_iff](ReturnCalPoint.lean#L57)

Theorem

```lean
theorem ca_axial_iff (r : ReturnsAt K e f o) :
    (∀ x, Radial (Links K) e x → ∃ y t, ca_leg K o x y t) ↔
      ∀ x, ∃ y t, ca_leg K o x y t
```

## ReturnCalMeasure

### [ca_complement](ReturnCalMeasure.lean#L36)

Theorem

```lean
theorem ca_complement (r : ReturnsAt K e f o) (x y u v : X) :
    (∃ s, ReadS K x y s ∧ ReadS K u v s) ↔ ∃ q, ReadQ K x y q ∧ ReadQ K u v q
```

### [ca_quadrance](ReturnCalMeasure.lean#L63)

Theorem

```lean
theorem ca_quadrance (r : ReturnsAt K e f o) :
    ca_leg K o x y t ↔ K y x t ∧ K y y t ∧ ∃ q, ReadQ K o y q ∧ ReadQ K y x q
```

### [ca_equal](ReturnCalMeasure.lean#L68)

Theorem

```lean
theorem ca_equal (r : ReturnsAt K e f o) (a : ca_leg K o x y t) (b : ca_leg K o x z u)
    {i j : X} (l : ReadQ K o y i) (k : ReadQ K o z j) : i=j
```

## ReturnCalTwo

### [ca_two](ReturnCalTwo.lean#L37)

Theorem

```lean
theorem ca_two (r : ReturnsAt K e f o) (nx : x≠o)
    (heat : ∃ w, Temperature.Response K e f x 3 2 w) (z : X) :
    ∃ y t, ca_leg K o x y t ∧ y≠z
```

## ReturnCalCount

### [ca_circle](ReturnCalCount.lean#L37)

Theorem

```lean
theorem ca_circle (r : ReturnsAt K e f o) (xe : K x e t) (xx : K x x t)
    (gx : Grid (Links K) e f a b x) :
    (∃ u v h k, K u v h ∧ K v u k ∧ h≠k) ∨
      ∃ i j, Times (Links K) e f a a i ∧ Times (Links K) e f b b j ∧
        Plus (Links K) e f i j a ∧ Projective.pairing (Links K) e x x a
```

### [ca_three](ReturnCalCount.lean#L66)

Theorem

```lean
theorem ca_three (r : ReturnsAt K e f o)
    (a1 : K x e t) (b1 : K x x t) (a2 : K y e t) (b2 : K y y t)
    (a3 : K z e t) (b3 : K z z t) (xy : x≠y) (yz : y≠z) (zx : z≠x) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b
```

## ReturnCalFresh

### [ca_excluded](ReturnCalFresh.lean#L37)

Theorem

```lean
theorem ca_excluded (p : Spine Q e f o) (rb : Radial Q e b) (nb : ¬ Origin Q b)
    {S : X → Prop} (batch : Batch S) :
    ∃ U, FiniteSites U ∧ U e ∧ (∀ u, U u → UnitFactor Q e f u) ∧
      ∀ {z a c u}, S z → Grid Q e f a c z → Times Q e f u b c → UnitFactor Q e f u → U u
```

### [ca_fresh](ReturnCalFresh.lean#L78)

Theorem

```lean
theorem ca_fresh (r : ReturnsAt K e f o) (full : cl_full K)
    (ra : Radial (Links K) e a) (sk : SquareValue (Links K) e f k)
    (nk : ¬ Origin (Links K) k) {S : X → Prop} (batch : Batch S) :
    ∃ y c d, Grid (Links K) e f a c y ∧ Adjoint (Links K) e f c d ∧
      Times (Links K) e f c d k ∧ (∀ z, S z → ¬ SameRow (Links K) y z)
```

## ReturnCalEscape

### [ca_law](ReturnCalEscape.lean#L35)

Theorem

```lean
theorem ca_law (r : ReturnsAt K e f o) :
    cl_full K ↔ ((∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b)
```

### [ca_map](ReturnCalEscape.lean#L42)

Theorem

```lean
theorem ca_map (br : Bridge Q Q D) {S : X → Prop} (fs : Batch S) :
    ∃ T, Batch T ∧ ∀ x, S x → ∃ u, T u ∧ D x u
```

### [ca_any](ReturnCalEscape.lean#L59)

Theorem

```lean
theorem ca_any (r : ReturnsAt K e f o) (full : cl_full K) (nx : ¬ Origin (Links K) x)
    {S : X → Prop} (fs : Batch S) :
    ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```

## ReturnCalTest

### [ca_sentence](ReturnCalTest.lean#L38)

Definition

```lean
def ca_sentence (K : X → X → X → Prop) :=
  ∃ o e, (∀ x, K o x e) ∧
    ∀ x d a b, K x x d → x≠o →
      ∃ y t u, y≠a ∧ y≠b ∧ K y x t ∧ K y y t ∧ K t t u ∧ K d e u
```

### [ca_test](ReturnCalTest.lean#L44)

Theorem

```lean
theorem ca_test (r : ReturnsAt K e f o) :
    ca_sentence K ↔ ∀ x a b, x≠o → ∃ y t, ca_leg K o x y t ∧ y≠a ∧ y≠b
```

### [ca_origin](ReturnCalTest.lean#L60)

Theorem

```lean
theorem ca_origin (r : ReturnsAt K e f o) (x : X) : x=o ∨ x≠o
```

### [ca_force](ReturnCalTest.lean#L69)

Theorem

```lean
theorem ca_force (r : ReturnsAt K e f o) (h : ca_sentence K) : cl_full K
```

## ReturnCalReturn

### [ca_extend](ReturnCalReturn.lean#L36)

Theorem

```lean
theorem ca_extend (r : ReturnsAt K e f o) :
    ca_sentence K ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```

### [ca_iff](ReturnCalReturn.lean#L47)

Theorem

```lean
theorem ca_iff (r : ReturnsAt K e f o) : ca_sentence K ↔ cl_full K
```

### [ca_table](ReturnCalReturn.lean#L52)

Theorem

```lean
theorem ca_table : Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ca_sentence K
```

### [ca_datum](ReturnCalReturn.lean#L63)

Theorem

```lean
theorem ca_datum (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ca_sentence K
```

### [ca_marked](ReturnCalReturn.lean#L71)

Theorem

```lean
theorem ca_marked :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔
      dg_base Q e o ∧ ca_sentence (Dual Q e true)
```

## ReturnCalBranch

### [ca_one](ReturnCalBranch.lean#L37)

Theorem

```lean
theorem ca_one (r : ReturnsAt K e f o) (nx : x≠o) :
    (∀ z, ∃ y t, ca_leg K o x y t ∧ y≠z) ↔ ∃ w, Temperature.Response K e f x 3 2 w
```

### [ca_branch](ReturnCalBranch.lean#L46)

Theorem

```lean
theorem ca_branch (r : ReturnsAt K e f o) (all : ∀ x, ∃ y t, ca_leg K o x y t) :
    (ca_sentence K ↔ ct_pair r.spine) ∧
    (ca_sentence K ↔ ∃ x y z t, ca_leg K o e x t ∧ ca_leg K o e y t ∧
      ca_leg K o e z t ∧ x≠y ∧ y≠z ∧ z≠x)
```

### [ca_exact_two](ReturnCalBranch.lean#L69)

Theorem

```lean
theorem ca_exact_two (r : ReturnsAt K e f o) (all : ∀ x, ∃ y t, ca_leg K o x y t)
    (no : ¬ ca_sentence K) :
    ∃ x y t, ca_leg K o e x t ∧ ca_leg K o e y t ∧ ¬ SameRow (Links K) x y ∧
      ∀ z u, ca_leg K o e z u → u=t ∧ (SameRow (Links K) z x ∨ SameRow (Links K) z y)
```

## ReturnCalHistory

### [ca_stable](ReturnCalHistory.lean#L38)

Theorem

```lean
theorem ca_stable (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ Agree (ReadQ K) (ReadQ L)
```

### [ca_history](ReturnCalHistory.lean#L53)

Theorem

```lean
theorem ca_history (r : ReturnsAt K e f o) :
    ca_sentence K ↔
      ∀ x, x≠o → ∃ t q, ∀ S : X → Prop, Batch S →
        ∃ y, (∀ z, S z → ¬ SameRow (Links K) y z) ∧
          ∀ L, dg_run K L → L y x t ∧ L y y t ∧ ReadQ L o y q ∧ ReadQ L y x q
```

## ReturnCalSolution

### [ca_products](ReturnCalSolution.lean#L37)

Theorem

```lean
theorem ca_products (r : ReturnsAt K e f o) (h : ca_sentence K) :
    let p := r.spine
    let neg := polar_code_neg p
    let eq := polar_code_eq
    ∃ I, ordered_phase p I ∧ ¬ eq (polar_code_star p I) I ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ v,
        let B := ordered_boost p v
        let C := ordered_compact p
        let S := fun x => B (B x)
        let A := fun x => C (ordered_scale p I v) (C v x)
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (neg (polar_code_one (Links K) e)) (S (S x)))) ∧
        ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, eq (H (S x) y) (H x (S y)) ∧ eq (H (A x) y) (neg (H x (A y)))
```

### [ca_record](ReturnCalSolution.lean#L59)

Theorem

```lean
theorem ca_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    R (ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (∀ x, (∃ y t, ca_leg K o x y t) ↔ ∃ w, Temperature.Response K e f x 3 2 w) ∧
    R (ir_datum (Links K) ↔ ca_sentence K) ∧
    R (ca_sentence K ↔ ∀ x, x≠o → ∃ t q, ∀ S : X → Prop, Batch S →
      ∃ y, (∀ z, S z → ¬ SameRow (Links K) y z) ∧
        ∀ L, dg_run K L → L y x t ∧ L y y t ∧ ReadQ L o y q ∧ ReadQ L y x q) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [ca_solution](ReturnCalSolution.lean#L76)

Theorem

```lean
theorem ca_solution (h : Thin (Links K) ∧ ir_table K) :
    ∃ e f o, let L := Dual (Links K) e false
      ∀ n, fold_record K n (ReturnsAt K e f o ∧ Partners K L e f o ∧
        IntrinsicChart K e f o ∧ PointLogic K ∧ ca_sentence K ∧
        (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
        (∀ x, x≠o → ∀ S : X → Prop, Batch S →
          ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z) ∧
        (Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ca_sentence K) ∧
        (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P))
```

## ReturnCalModels

### [ca_none](ReturnCalModels.lean#L36)

Theorem

```lean
theorem ca_none :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ A, dg_run K A → Agree K A ∧ ∃ B, FullReply A B ∧ dg_run K B ∧ Expands A B) ∧
      (∃ d, ordered_products r.spine d) ∧ (¬ ∃ y t, ca_leg K o e y t) ∧ ¬ ca_sentence K
```

### [ca_real](ReturnCalModels.lean#L52)

Theorem

```lean
theorem ca_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K (Dual (Links K) e false) e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, x≠o → ∀ z, ∃ y t, ca_leg K o x y t ∧ y≠z) ∧
      (∃ x y t, ca_leg K o e x t ∧ ca_leg K o e y t ∧ ¬ SameRow (Links K) x y ∧
        ∀ z u, ca_leg K o e z u → u=t ∧ (SameRow (Links K) z x ∨ SameRow (Links K) z y)) ∧
      ¬ ct_pair r.spine ∧ ¬ ca_sentence K
```

### [ca_example](ReturnCalModels.lean#L66)

Theorem

```lean
theorem ca_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧ ca_sentence K ∧
      ct_pair r.spine ∧ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
        ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z
```
