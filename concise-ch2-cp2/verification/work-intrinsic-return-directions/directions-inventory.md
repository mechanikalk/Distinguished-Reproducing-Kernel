# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [directions-audit.json](directions-audit.json).

## ReturnDirectionBase

### [dr_pair](ReturnDirectionBase.lean#L40)

Definition

```lean
def dr_pair (K : X → X → X → Prop) (M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧
    ∀ {x y u v}, M x u → N y v → ∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)
```

### [dr_ray](ReturnDirectionBase.lean#L45)

Definition

```lean
def dr_ray (Q : X → X → Prop) (M : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ Radial Q x y
```

### [dr_reverse](ReturnDirectionBase.lean#L48)

Theorem

```lean
theorem dr_reverse (p : dr_pair K M N) : dr_pair K N M
```

### [dr_inv](ReturnDirectionBase.lean#L51)

Theorem

```lean
theorem dr_inv (p : dr_pair K M N) : dr_pair K (Reverse M) (Reverse N)
```

### [dr_edge](ReturnDirectionBase.lean#L54)

Theorem

```lean
theorem dr_edge (p : dr_pair K M N) (mx : M x u) (ny : N y v) :
    Links K x y ↔ Links K u v
```

## ReturnDirectionAdd

### [dr_origin](ReturnDirectionAdd.lean#L38)

Theorem

```lean
theorem dr_origin (p : dr_pair K M N) (mx : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u
```

### [dr_lift](ReturnDirectionAdd.lean#L50)

Theorem

```lean
theorem dr_lift (p : dr_pair K M N) (mx : M x u) (h : Radial (Links K) x y) :
    ∃ v, M y v ∧ Radial (Links K) u v
```

### [dr_same](ReturnDirectionAdd.lean#L60)

Theorem

```lean
theorem dr_same (p : dr_pair K M N) (nk : N k l) (mx : M x u) (my : M y v)
    (h : Same (Links K) k x y) : Same (Links K) l u v
```

### [dr_probe](ReturnDirectionAdd.lean#L68)

Theorem

```lean
theorem dr_probe (p : dr_pair K M N) (h : ProbeSum (Links K) L) :
    ProbeSum (Links K) (fun u v w => ∃ x y z, M x u ∧ M y v ∧ M z w ∧ L x y z)
```

### [dr_add](ReturnDirectionAdd.lean#L87)

Theorem

```lean
theorem dr_add (p : dr_pair K M N) (mx : M x u) (my : M y v) (mz : M z w)
    (h : IntrinsicSum (Links K) x y z) : IntrinsicSum (Links K) u v w
```

## ReturnDirectionTransfer

### [dr_keep](ReturnDirectionTransfer.lean#L40)

Theorem

```lean
theorem dr_keep (p : dr_pair K M N) (mx : M x u) (ny : N y v) (ma : M a b)
    (k : sh_keep (Links K) x y a) : sh_keep (Links K) u v b
```

### [dr_shift_probe](ReturnDirectionTransfer.lean#L48)

Theorem

```lean
theorem dr_shift_probe (p : dr_pair K M N) (mx : M x u) (ny : N y v)
    (test : sh_probe K x y w) : sh_probe K u v w
```

### [dr_shift_entry](ReturnDirectionTransfer.lean#L56)

Theorem

```lean
theorem dr_shift_entry (p : dr_pair K M N) (mx : M x u) (ny : N y v) (z : X) :
    sh_table K x y z ↔ sh_table K u v z
```

### [dr_transfer](ReturnDirectionTransfer.lean#L64)

Theorem

```lean
theorem dr_transfer (p : dr_pair K M N) (g : Agree (sh_table K) L) : dr_pair L M N
```

### [dr_mutual](ReturnDirectionTransfer.lean#L70)

Theorem

```lean
theorem dr_mutual (kl : Agree (sh_table K) L) (lk : Agree (sh_table L) K) :
    dr_pair K M N ↔ dr_pair L M N
```

### [dr_partners](ReturnDirectionTransfer.lean#L74)

Theorem

```lean
theorem dr_partners (du : Partners K L e f o) : dr_pair K M N ↔ dr_pair L M N
```

## ReturnDirectionRigid

### [dr_roots](ReturnDirectionRigid.lean#L41)

Theorem

```lean
theorem dr_roots (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : x≠e) (cx : Cube Q e x e) (xy : Times Q e f x y e)
    (nu : u≠e) (cu : Cube Q e u e) (uv : Times Q e f u v e) :
    u=x ∨ u=y
```

### [dr_difference](ReturnDirectionRigid.lean#L56)

Theorem

```lean
theorem dr_difference (p : Spine Q e f o)
    (xd : Plus Q e f x d u) (yb : Plus Q e f y b v)
    (ex : Plus Q e f e x m) (ey : Plus Q e f e y n) (qn : Times Q e f q n m)
    (eu : Plus Q e f e u l) (ev : Plus Q e f e v k) (qk : Times Q e f q k l) :
    Times Q e f q b d
```

### [dr_no_twist](ReturnDirectionRigid.lean#L73)

Theorem

```lean
theorem dr_no_twist (p : Spine Q e f o)
    (ex : Plus Q e f e x m) (ey : Plus Q e f e y n) (qn : Times Q e f q n m)
    (qy : Times Q e f q y x) : q=e
```

### [dr_scales](ReturnDirectionRigid.lean#L81)

Theorem

```lean
theorem dr_scales (p : Spine Q e f o)
    (ee : Plus Q e f e e d) (de : Plus Q e f d e h)
    (xx : Plus Q e f x x u) (ux : Plus Q e f u x s) :
    Times Q e f x d u ∧ Times Q e f x h s
```

### [dr_rigid](ReturnDirectionRigid.lean#L96)

Theorem

```lean
theorem dr_rigid (r : ReturnsAt K e f o)
    (xx : Plus (Links K) e f x x u) (yy : Plus (Links K) e f y y v)
    (ux : Plus (Links K) e f u x s) (vy : Plus (Links K) e f v y t)
    (first : K x e a) (first' : K y e a)
    (second : K u e b) (second' : K v e b)
    (third : K s e c) (third' : K t e c) : x=y
```

## ReturnDirectionPairing

### [dr_match](ReturnDirectionPairing.lean#L39)

Theorem

```lean
theorem dr_match (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing (Links K) e x y a)
    (uv : Projective.pairing (Links K) e u v b) : ∃ t, K a e t ∧ K b e t
```

### [dr_pairing](ReturnDirectionPairing.lean#L48)

Theorem

```lean
theorem dr_pairing (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing (Links K) e x y a)
    (uv : Projective.pairing (Links K) e u v b) : a=b
```

### [dr_signed](ReturnDirectionPairing.lean#L71)

Theorem

```lean
theorem dr_signed (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (sign : Bool) (z : X) :
    Dual (Links K) e sign x y z ↔ Dual (Links K) e sign u v z
```

## ReturnDirectionColumns

### [dr_components](ReturnDirectionColumns.lean#L38)

Theorem

```lean
theorem dr_components (p : Spine Q e f o) (gx : Grid Q e f a b x) :
    Projective.pairing Q e x e a ∧ Projective.pairing Q e x f b
```

### [dr_column](ReturnDirectionColumns.lean#L49)

Theorem

```lean
theorem dr_column (p : Spine Q e f o) (y : X) :
    ∃ a b, Radial Q e a ∧ Radial Q e b ∧ Projective.pairing Q e f y b ∧
      ∀ {x i j s t v}, Grid Q e f i j x → Times Q e f i a s → Times Q e f j b t →
        Plus Q e f s t v → Projective.pairing Q e x y v
```

### [dr_image](ReturnDirectionColumns.lean#L62)

Theorem

```lean
theorem dr_image (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (ny : N y e) (nz : N z f) (mx : M x u)
    (a₁ : Projective.pairing (Links K) e x y a) (a₂ : Projective.pairing (Links K) e x z b) :
    Grid (Links K) e f a b u
```

### [dr_align](ReturnDirectionColumns.lean#L72)

Theorem

```lean
theorem dr_align (p : Spine Q e f o) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ca : Times Q e f k a c) (db : Times Q e f k b d) : Aligned Q x y
```

## ReturnDirectionQuad

### [dr_quadratic](ReturnDirectionQuad.lean#L40)

Theorem

```lean
theorem dr_quadratic (r : ReturnsAt K e f o) (full : cl_full K)
    (ra : Radial (Links K) e a) (rb : Radial (Links K) e b)
    (rc : Radial (Links K) e c) (rd : Radial (Links K) e d)
    (nb : ¬ Origin (Links K) b) :
    ∃ x u v w z, Radial (Links K) e x ∧ Times (Links K) e f b x u ∧
      Plus (Links K) e f a u v ∧ Times (Links K) e f d x w ∧
      Plus (Links K) e f c w z ∧ Times (Links K) e f v x z
```

## ReturnDirectionSwap

### [dr_swap](ReturnDirectionSwap.lean#L39)

Definition

```lean
def dr_swap (Q : X → X → Prop) (e f a x y : X) :=
  ∃ u v w, Grid Q e f u v x ∧ Times Q e f a v w ∧ Grid Q e f w u y
```

### [dr_swap_covers](ReturnDirectionSwap.lean#L42)

Theorem

```lean
theorem dr_swap_covers (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) : Covers (dr_swap (Links K) e f a)
```

### [dr_swap_form](ReturnDirectionSwap.lean#L58)

Theorem

```lean
theorem dr_swap_form (p : Spine Q e f o) (ab : Abelian Q e f)
    (bd : Adjoint Q e f b d) (ad : Times Q e f a d e)
    (xu : dr_swap Q e f a x u) (yv : dr_swap Q e f b y v) :
    ∃ t, Projective.pairing Q e x y t ∧ Projective.pairing Q e u v t
```

### [dr_swap_pair](ReturnDirectionSwap.lean#L76)

Theorem

```lean
theorem dr_swap_pair (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) :
    ∃ b, dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f b)
```

### [dr_swap_root](ReturnDirectionSwap.lean#L93)

Theorem

```lean
theorem dr_swap_root (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (xy : dr_swap (Links K) e f a x y) (ray : Radial (Links K) x y) :
    ∃ k, Times (Links K) e f k k a
```

## ReturnDirectionSwapAxes

### [dr_swap_axes](ReturnDirectionSwapAxes.lean#L40)

Theorem

```lean
theorem dr_swap_axes (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    ¬ Origin (Links K) e ∧ ¬ Origin (Links K) f ∧ ¬ Radial (Links K) e f ∧
    dr_swap (Links K) e f a e f ∧ dr_swap (Links K) e f a f a
```

### [dr_swap_twice](ReturnDirectionSwapAxes.lean#L51)

Theorem

```lean
theorem dr_swap_twice (r : ReturnsAt K e f o) :
    (∃ y, dr_swap (Links K) e f a x y ∧ dr_swap (Links K) e f a y z) ↔
    ProjectiveScale (Links K) e a x z
```

### [dr_swap_returns](ReturnDirectionSwapAxes.lean#L68)

Theorem

```lean
theorem dr_swap_returns (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) (x : X) :
    ∃ y z, dr_swap (Links K) e f a x y ∧ dr_swap (Links K) e f a y z ∧
      Radial (Links K) x z
```

### [dr_swap_iff](ReturnDirectionSwapAxes.lean#L80)

Theorem

```lean
theorem dr_swap_iff (r : ReturnsAt K e f o) :
    dr_ray (Links K) (dr_swap (Links K) e f a) ↔ ∃ k, Times (Links K) e f k k a
```

### [dr_swap_aligned_root](ReturnDirectionSwapAxes.lean#L102)

Theorem

```lean
theorem dr_swap_aligned_root (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (xy : dr_swap (Links K) e f a x y) (ray : Aligned (Links K) x y) :
    ∃ k, Times (Links K) e f k k a
```

## ReturnDirectionEigen

### [dr_invariant](ReturnDirectionEigen.lean#L42)

Definition

```lean
def dr_invariant (Q : X → X → Prop) (M : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ Aligned Q x y
```

### [dr_spectral](ReturnDirectionEigen.lean#L47)

Definition

```lean
def dr_spectral (K : X → X → X → Prop) :=
  ∀ M N, dr_pair K M N → dr_invariant (Links K) M
```

### [dr_eigen](ReturnDirectionEigen.lean#L52)

Theorem

```lean
theorem dr_eigen (r : ReturnsAt K e f o) (full : cl_full K) : dr_spectral K
```

## ReturnDirectionTurns

### [dr_action](ReturnDirectionTurns.lean#L39)

Definition

```lean
def dr_action (K : X → X → X → Prop) (M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v z}, M x u → N y v → K x y z → K u v z
```

### [dr_both](ReturnDirectionTurns.lean#L42)

Theorem

```lean
theorem dr_both (r : ReturnsAt K e f o) : dr_action K M N ↔ dr_pair K M N
```

### [dr_turn](ReturnDirectionTurns.lean#L59)

Definition

```lean
def dr_turn (Q : X → X → Prop) (M : X → X → Prop) :=
  (∃ x y, ¬ Origin Q x ∧ M x y ∧ ¬ Aligned Q x y) ∧
    ∀ {x y z}, M x y → M y z → Aligned Q x z
```

### [dr_test](ReturnDirectionTurns.lean#L63)

Definition

```lean
def dr_test (K : X → X → X → Prop) :=
  ∀ M N, dr_action K M N → dr_turn (Links K) M → dr_invariant (Links K) M
```

### [dr_exchange](ReturnDirectionTurns.lean#L66)

Theorem

```lean
theorem dr_exchange (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    dr_turn (Links K) (dr_swap (Links K) e f a)
```

### [dr_test_full](ReturnDirectionTurns.lean#L74)

Theorem

```lean
theorem dr_test_full (r : ReturnsAt K e f o) (test : dr_test K) : cl_full K
```

### [dr_iff](ReturnDirectionTurns.lean#L86)

Theorem

```lean
theorem dr_iff (r : ReturnsAt K e f o) : dr_spectral K ↔ cl_full K
```

### [dr_restricted](ReturnDirectionTurns.lean#L89)

Theorem

```lean
theorem dr_restricted (r : ReturnsAt K e f o) : dr_test K ↔ dr_spectral K
```

## ReturnDirectionKernels

### [dr_calibration](ReturnDirectionKernels.lean#L40)

Theorem

```lean
theorem dr_calibration (r : ReturnsAt K e f o) (s : ReturnsAt L i j k)
    (q : Equivalent (Links K) (Links L)) :
    (Agree K L ∧ Agree (sh_table K) (sh_table L)) ↔
      ∀ a, dg_uniform K a ↔ dg_uniform L a
```

### [dr_kernels](ReturnDirectionKernels.lean#L60)

Theorem

```lean
theorem dr_kernels (rep : ∃ L, FullReply K L ∧ Expands K L) :
    ∃ e f o, ReturnsAt K e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (Dual (Links K) e true) ∧ Agree (sh_table K) (Dual (Links K) e false) ∧
      (∀ i j k L, ReturnsAt K i j k → (Partners K L i j k ↔ Agree L (sh_table K))) ∧
      (∀ M N, dr_action K M N → dr_pair (sh_table K) M N)
```

## ReturnDirectionQuarter

### [dr_quarter](ReturnDirectionQuarter.lean#L40)

Theorem

```lean
theorem dr_quarter (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f a) ∧
    dr_turn (Links K) (dr_swap (Links K) e f a) ∧
    (dr_invariant (Links K) (dr_swap (Links K) e f a) ↔
      ∃ i, Times (Links K) e f i i a)
```

### [dr_quarter_cycle](ReturnDirectionQuarter.lean#L60)

Theorem

```lean
theorem dr_quarter_cycle (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    dr_invariant (Links K) (dr_swap (Links K) e f a) ↔ cl_identity K e
```

## ReturnDirectionPolar

### [dr_polar](ReturnDirectionPolar.lean#L42)

Theorem

```lean
theorem dr_polar (du : Partners K L e f o) (x y : X) :
    (Origin (Links K) x ↔ Origin (Links L) x) ∧
    (Radial (Links K) x y ↔ Radial (Links L) x y) ∧
    (SameRow (Links K) x y ↔ SameRow (Links L) x y)
```

### [dr_polar_dir](ReturnDirectionPolar.lean#L73)

Theorem

```lean
theorem dr_polar_dir (du : Partners K L e f o) :
    dr_invariant (Links K) M ↔ dr_invariant (Links L) M
```

### [dr_polar_test](ReturnDirectionPolar.lean#L79)

Theorem

```lean
theorem dr_polar_test (du : Partners K L e f o) : dr_spectral K ↔ dr_spectral L
```

### [dr_thermal](ReturnDirectionPolar.lean#L85)

Theorem

```lean
theorem dr_thermal (du : Partners K L e f o) :
    dr_spectral L ↔ cl_identity K e ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

## ReturnDirectionFixed

### [dr_law](ReturnDirectionFixed.lean#L40)

Definition

```lean
def dr_law (K : X → X → X → Prop) :=
  (∃ L, FullReply K L ∧ Expands K L) ∧ dr_test K
```

### [dr_fixed](ReturnDirectionFixed.lean#L43)

Theorem

```lean
theorem dr_fixed : dr_law K ↔ it_law K
```

### [dr_selection](ReturnDirectionFixed.lean#L52)

Theorem

```lean
theorem dr_selection : dr_law K ↔ Thin (Links K) ∧ ∃ e L, it_run (Links K) e K L
```

### [dr_joint](ReturnDirectionFixed.lean#L55)

Theorem

```lean
theorem dr_joint (h : fj_cell Q e o K) :
    (dr_law K ↔ fj_datum Q) ∧ (dr_test K ↔ fj_twice Q e o) ∧
    (dr_spectral (sh_table K) ↔ it_patch K (UnitInterior (Links K)))
```

### [dr_record](ReturnDirectionFixed.lean#L65)

Theorem

```lean
theorem dr_record (h : dr_law K) (n : Nat) :
    fold_record K n
      (dr_law K ∧ dr_spectral K ∧ dr_spectral (sh_table K) ∧
       (∃ e, (∀ a, dg_uniform K a ↔ a=e) ∧ Agree K (Dual (Links K) e true) ∧
         Agree (sh_table K) (Dual (Links K) e false)) ∧
       (∀ M N, dr_pair K M N ↔ dr_pair (sh_table K) M N) ∧
       (∀ (Y : Type) (A : Y → Y → Y → Prop),
         dr_law A ↔ Thin (Links A) ∧ ∃ i B, it_run (Links A) i A B) ∧
       (∀ j P, fold_record K j P ↔ P))
```

## ReturnDirectionFourth

### [dr_fourth_obstruction](ReturnDirectionFourth.lean#L42)

Theorem

```lean
theorem dr_fourth_obstruction (r : ReturnsAt K e f o)
    (miss : ∀ w, ¬ Temperature.Response K e f e 3 2 w)
    (ee : Plus (Links K) e f e e d) (fa : Adjoint (Links K) e f a a)
    (aa : Times (Links K) e f a a d) :
    ¬ ∃ x y, ¬ Origin (Links K) x ∧ dr_swap (Links K) e f a x y ∧ Aligned (Links K) x y
```

### [dr_fourth_closed](ReturnDirectionFourth.lean#L58)

Theorem

```lean
theorem dr_fourth_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Agree K (Dual (Links K) e true) ∧
      Agree L (Dual (Links K) e false) ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      Expands K K ∧ History.Continues K e f o ∧ ordered_grows K e ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ∃ d a b, Plus (Links K) e f e e d ∧ Adjoint (Links K) e f a a ∧
        Times (Links K) e f a a d ∧ ¬ Origin (Links K) a ∧
        dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f b) ∧
        ¬ ∃ x y, ¬ Origin (Links K) x ∧ dr_swap (Links K) e f a x y ∧ Aligned (Links K) x y
```

## ReturnDirectionExamples

### [dr_closed](ReturnDirectionExamples.lean#L41)

Theorem

```lean
theorem dr_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ dr_law K ∧ dr_spectral K ∧ dr_spectral (sh_table K) ∧
      (∀ M N, dr_pair K M N ↔ dr_pair (sh_table K) M N) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)))
```

### [dr_real_closed](ReturnDirectionExamples.lean#L56)

Theorem

```lean
theorem dr_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      Plus (Links K) e f e a o ∧ M=dr_swap (Links K) e f a ∧
      dr_pair K M M ∧ dr_pair (sh_table K) M M ∧ dr_turn (Links K) M ∧
      ¬ dr_invariant (Links K) M ∧ ¬ dr_invariant (Links (sh_table K)) M
```

### [dr_gap_closed](ReturnDirectionExamples.lean#L74)

Theorem

```lean
theorem dr_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ dr_test K ∧ ¬ dr_spectral L ∧ ¬ it_patch K (UnitInterior (Links K))
```
