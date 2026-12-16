# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [next-audit.json](next-audit.json).

## ReturnNextBalance

### [nx_middle](ReturnNextBalance.lean#L36)

Theorem

```lean
theorem nx_middle (p : Spine Q e f o)
    (mx : Plus Q e f m x y) (yx : Plus Q e f y x t)
    (ma : Plus Q e f m a b) (ba : Plus Q e f b a t) : x=a ∧ y=b
```

### [nx_offsets](ReturnNextBalance.lean#L60)

Theorem

```lean
theorem nx_offsets (p : Spine Q e f o)
    (ab : Times Q e f a b d) (sum : Plus Q e f a b c) (mid : Plus Q e f e d h)
    (ea : Plus Q e f e a x) (eb : Plus Q e f e b y) (xy : Times Q e f x y t)
    (au : Plus Q e f a u e) (bv : Plus Q e f b v e) (uv : Times Q e f u v m) :
    Plus Q e f m c h ∧ Plus Q e f h c t
```

## ReturnNextRoots

### [nx_resolve](ReturnNextRoots.lean#L63)

Theorem

```lean
theorem nx_resolve (p : Spine Q e f o) (ab : Abelian Q e f)
    {r s r' s' x' y' : X}
    (xy : Times Q e f x y t) (uv : Times Q e f u v m)
    (rs : Times Q e f r s t) (rs' : Times Q e f r' s' m)
    (ex : Plus Q e f e a x) (ey : Plus Q e f e b y)
    (au : Plus Q e f a u e) (bv : Plus Q e f b v e)
    (er : Plus Q e f e x' r) (es : Plus Q e f e y' s)
    (ur : Plus Q e f x' r' e) (vs : Plus Q e f y' s' e) :
    (a=x' ∧ b=y') ∨ (a=y' ∧ b=x')
```

### [nx_unordered](ReturnNextRoots.lean#L36)

Theorem

```lean
theorem nx_unordered (p : Spine Q e f o) (ab : Abelian Q e f)
    (xy : Times Q e f x y t) (cd : Times Q e f c d t)
    (sum : Plus Q e f x y a) (same : Plus Q e f c d a) :
    (x=c ∧ y=d) ∨ (x=d ∧ y=c)
```

## ReturnNextMagnitudes

### [nx_magnitudes](ReturnNextMagnitudes.lean#L69)

Theorem

```lean
theorem nx_magnitudes (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (s : Bool) (l : Dual Q e s x y z) (g : Dual Q e s u v z) :
    ∃ a b c d t, Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧
      Projective.form Q e s u v c ∧ Projective.form Q e s v u d ∧
      Times Q e f a b t ∧ Times Q e f c d t
```

### [nx_norm](ReturnNextMagnitudes.lean#L52)

Theorem

```lean
theorem nx_norm (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (ax : Adjoint Q e f a x) (by' : Adjoint Q e f b y)
    (ca : Cube Q e a z) (cb : Cube Q e b z) :
    ∃ t, Times Q e f a x t ∧ Times Q e f b y t
```

### [nx_reciprocal](ReturnNextMagnitudes.lean#L36)

Theorem

```lean
theorem nx_reciprocal (p : Spine Q e f o)
    (g : (Origin Q u ∧ Origin Q z) ∨ Projective.inverse Q e u z)
    (l : (Origin Q v ∧ Origin Q z) ∨ Projective.inverse Q e v z) : u=v
```

## ReturnNextEcho

### [nx_echo](ReturnNextEcho.lean#L35)

Definition

```lean
def nx_echo (K : X → X → X → Prop) (x y u v : X) :=
  ∃ z, K x y z ∧ (K u v z ∨ K v u z)
```

### [nx_forms](ReturnNextEcho.lean#L40)

Theorem

```lean
theorem nx_forms (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (s : Bool) (agree : Agree K (Dual Q e s)) (hit : nx_echo K x y u v) :
    ∃ a b c d t, Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧
      Projective.form Q e s u v c ∧ Projective.form Q e s v u d ∧
      Times Q e f a b t ∧ Times Q e f c d t
```

### [nx_joint](ReturnNextEcho.lean#L72)

Theorem

```lean
theorem nx_joint (du : Partners K L e f o)
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u
```

### [nx_minus](ReturnNextEcho.lean#L60)

Theorem

```lean
theorem nx_minus (p : Spine Q e f o)
    (pair : Projective.pairing Q e x y d) (form : Projective.form Q e false x y a) :
    Plus Q e f d a e
```

### [nx_plus](ReturnNextEcho.lean#L53)

Theorem

```lean
theorem nx_plus (p : Spine Q e f o)
    (pair : Projective.pairing Q e x y d) (form : Projective.form Q e true x y a) :
    Plus Q e f e d a
```

## ReturnNextProbes

### [nx_echo_iff](ReturnNextProbes.lean#L39)

Theorem

```lean
theorem nx_echo_iff (du : Partners K L e f o) :
    (nx_echo K x y u v ∧ nx_echo L x y u v) ↔
    (SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u)
```

### [nx_fixed](ReturnNextProbes.lean#L58)

Theorem

```lean
theorem nx_fixed (du : Partners K L e f o)
    (xy : Projective.pairing (Links K) e x y d)
    (yx : Projective.pairing (Links K) e y x d)
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    Projective.pairing (Links K) e u v d ∧ Projective.pairing (Links K) e v u d
```

## ReturnNextInverse

### [nx_invert](ReturnNextInverse.lean#L36)

Theorem

```lean
theorem nx_invert (p : Spine Q e f o) (ab : Abelian Q e f)
    (cube : Cube Q e a x) :
    ∃ b y, Radial Q e b ∧ Cube Q e b y ∧
      ((Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y)
```

### [nx_reverse](ReturnNextInverse.lean#L63)

Theorem

```lean
theorem nx_reverse (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (xy : Dual Q e false x y u) (yx : Dual Q e false y x v) : Adjoint Q e f u v
```

### [nx_swap_inverse](ReturnNextInverse.lean#L55)

Theorem

```lean
theorem nx_swap_inverse (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y) :
    (Origin Q y ∧ Origin Q x) ∨ Projective.inverse Q e y x
```

## ReturnNextOutputs

### [nx_negative](ReturnNextOutputs.lean#L49)

Theorem

```lean
theorem nx_negative (du : Partners K L e f o) (cell : K x y u) : ∃ b, L b e u
```

### [nx_outputs](ReturnNextOutputs.lean#L61)

Theorem

```lean
theorem nx_outputs (du : Partners K L e f o) :
    (∃ x y, K x y u ∧ K y x v) ↔ ∃ x y, L x y u ∧ L y x v
```

### [nx_positive](ReturnNextOutputs.lean#L38)

Theorem

```lean
theorem nx_positive (du : Partners K L e f o) (cell : L x y u) : ∃ b, K b e u
```

## ReturnNextLaw

### [nx_as_compact](ReturnNextLaw.lean#L51)

Theorem

```lean
theorem nx_as_compact (du : Partners K L e f o)
    (cell : ∃ a b, K a b x ∨ L a b x) : ∃ a b, K a b x
```

### [nx_exchange](ReturnNextLaw.lean#L44)

Theorem

```lean
theorem nx_exchange : nx_return K L ↔ nx_return L K
```

### [nx_full](ReturnNextLaw.lean#L74)

Theorem

```lean
theorem nx_full (du : Partners K L e f o) : nx_return K L ↔ cl_full K
```

### [nx_restore](ReturnNextLaw.lean#L61)

Theorem

```lean
theorem nx_restore (du : Partners K L e f o)
    (edge : ∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v))
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    ∃ i j s t, K i j s ∧ K j i t ∧ SameProbes (Links K) x y s t
```

### [nx_return](ReturnNextLaw.lean#L37)

Definition

```lean
def nx_return (K L : X → X → X → Prop) :=
  ∀ x y, (∃ a b, K a b x ∨ L a b x) → (∃ c d, K c d y ∨ L c d y) →
    ∃ u v, (∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
      nx_echo K x y u v ∧ nx_echo L x y u v
```

## ReturnNextCubicBase

### [nx_cubic_sum](ReturnNextCubicBase.lean#L37)

Theorem

```lean
theorem nx_cubic_sum (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (fa : Adjoint (Links K) e f a b) (fd : Adjoint (Links K) e f d d)
    (prod : Times (Links K) e f a b c) (dd : Times (Links K) e f d d k)
    (tr : Plus (Links K) e f a b i) (twice : Plus (Links K) e f d d j)
    (sum : Plus (Links K) e f i c w) :
    Plus (Links K) e f j k w
```

## ReturnNextCubicCancel

### [nx_cubic_cancel](ReturnNextCubicCancel.lean#L36)

Theorem

```lean
theorem nx_cubic_cancel (p : Spine Q e f o)
    (ne : d≠e)
    (ic : Plus Q e f i c w) (jk : Plus Q e f j k w)
    (dc : Times Q e f d c x) (dk : Times Q e f d k y)
    (ix : Plus Q e f i x t) (jy : Plus Q e f j y t) : c=k
```

### [nx_cubic_double](ReturnNextCubicCancel.lean#L60)

Theorem

```lean
theorem nx_cubic_double (p : Spine Q e f o) (ab : Abelian Q e f)
    (at' : Times Q e f a b c) (dd : Times Q e f d d c)
    (add : Plus Q e f a b x) (twice : Plus Q e f d d x) : a=d
```

## ReturnNextCubicUnique

### [nx_cubic_unique](ReturnNextCubicUnique.lean#L38)

Theorem

```lean
theorem nx_cubic_unique (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (nd : ¬ Origin (Links K) d) (ne : d≠e)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (zy : K z y v) (ke : K k e v)
    (scaled : Projective.pairing (Links K) e z y b)
    (da : Times (Links K) e f d a b)
    (dd : Times (Links K) e f d d k) : a=d
```

## ReturnNextCubicRule

### [nx_cubic_build](ReturnNextCubicRule.lean#L62)

Theorem

```lean
theorem nx_cubic_build (r : ReturnsAt K e f o) (full : cl_full K) :
    nx_cubic_repeat K e
```

### [nx_cubic_read](ReturnNextCubicRule.lean#L45)

Theorem

```lean
theorem nx_cubic_read (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ed : M e d)
    (fd : Adjoint (Links K) e f d d) (nd : ¬ Origin (Links K) d) (ne : d≠e)
    (ae : K a e x) (ea : K e a y) (xy : K x y u) (de : K d e u)
    (xz : M x z) (dk : M d k) (zy : K z y v) (ke : K k e v) :
    Times (Links K) e f x x d
```

### [nx_cubic_repeat](ReturnNextCubicRule.lean#L38)

Definition

```lean
def nx_cubic_repeat (K : X → X → X → Prop) (e : X) :=
  ∀ x d M N, K x e d → K e x d → LinkedPair K M N → M e d →
    ∃ a s t u z w v, K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
      M s z ∧ M d w ∧ K z t v ∧ K w e v
```

### [nx_cubic_repeat_iff](ReturnNextCubicRule.lean#L79)

Theorem

```lean
theorem nx_cubic_repeat_iff (r : ReturnsAt K e f o) :
    nx_cubic_repeat K e ↔ cl_full K
```

## ReturnNextCubicTwist

### [nx_cubic_twist](ReturnNextCubicTwist.lean#L37)

Theorem

```lean
theorem nx_cubic_twist (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (rd : Radial (Links K) e d) (ra : Radial (Links K) e a) (bad : a≠d) :
    let Q := Links K
    ∃ m n z t, Plus Q e f e a m ∧ Plus Q e f e d n ∧ Times Q e f z n m ∧
      z≠e ∧ Cube Q e z e ∧ Adjoint Q e f z t ∧ Times Q e f z t e ∧ z≠t
```

## ReturnNextCubicEntry

### [nx_cubic_plain](ReturnNextCubicEntry.lean#L38)

Theorem

```lean
theorem nx_cubic_plain (r : ReturnsAt K e f o)
    (plain : ∀ x d, K x e d → K e x d → ∃ a s t u,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u) :
    (∃ D, ordered_products r.spine D) ∧
    (¬ cl_full K → ¬ ¬ ∃ z t, z≠e ∧ Cube (Links K) e z e ∧
      Adjoint (Links K) e f z t ∧ Times (Links K) e f z t e ∧ z≠t)
```

## ReturnNextInfiniteSearch

### [nx_inf_all](ReturnNextInfiniteSearch.lean#L37)

Theorem

```lean
theorem nx_inf_all (h : Batch I) (P : Y → Prop)
    (test : ∀ i, P i ∨ ¬ P i) :
    (∀ i, I i → P i) ∨ ¬ (∀ i, I i → P i)
```

### [nx_inf_codes](ReturnNextInfiniteSearch.lean#L69)

Definition

```lean
def nx_inf_codes (X : Type) (c : Nat → X × X → X) :=
  ∀ I : X × X → Prop, Batch I → ∀ F : X × X → X → Prop,
    (∀ i, I i → ∃ x, F i x) → ∃ n, ∀ i, I i → F i (c n i)
```

### [nx_inf_hit](ReturnNextInfiniteSearch.lean#L80)

Theorem

```lean
theorem nx_inf_hit (r : ReturnsAt K e f o) (x y u v : X) :
    let P := ∃ a b, K x y a ∧ K y x b ∧ SameProbes (Links K) u v a b
    P ∨ ¬ P
```

### [nx_inf_least](ReturnNextInfiniteSearch.lean#L49)

Theorem

```lean
theorem nx_inf_least (P : Nat → Prop) (test : ∀ n, P n ∨ ¬ P n)
    (hit : ∃ n, P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k
```

### [nx_inf_probe](ReturnNextInfiniteSearch.lean#L73)

Theorem

```lean
theorem nx_inf_probe (r : ReturnsAt K e f o) (x y u v : X) :
    SameProbes (Links K) x y u v ∨ ¬ SameProbes (Links K) x y u v
```

## ReturnNextInfiniteNext

### [nx_inf_next](ReturnNextInfiniteNext.lean#L86)

Definition

```lean
def nx_inf_next (K : X → X → X → Prop) (C : Nat → X × X → X)
    (S : X → Prop) (p z : X) :=
  ∃ y n, cl_bound K S y ∧ nx_inf_valid K S y (C n) ∧
    (∀ k, nx_inf_valid K S y (C k) → n ≤ k) ∧
    (Growth.Step K (fun x => Growth.Step K S x ∨ ∃ i, nx_inf_old K S i ∧ C n i=x) z ∨ z=p)
```

### [nx_inf_old](ReturnNextInfiniteNext.lean#L35)

Definition

```lean
def nx_inf_old (K : X → X → X → Prop) (S : X → Prop) (i : X × X) :=
  cl_emits K S i.1 ∧ cl_emits K S i.2
```

### [nx_inf_supply](ReturnNextInfiniteNext.lean#L69)

Theorem

```lean
theorem nx_inf_supply (r : ReturnsAt K e f o) (test : sy_table K)
    {C : Nat → X × X → X} (codes : nx_inf_codes X C)
    (fs : Batch S) (top : cl_bound K S y) : ∃ n, nx_inf_valid K S y (C n)
```

### [nx_inf_test](ReturnNextInfiniteNext.lean#L44)

Theorem

```lean
theorem nx_inf_test (r : ReturnsAt K e f o) (fs : Batch S)
    (split : ∀ a b : X, a=b ∨ a≠b) (y : X) (F : X × X → X) :
    nx_inf_valid K S y F ∨ ¬ nx_inf_valid K S y F
```

### [nx_inf_valid](ReturnNextInfiniteNext.lean#L38)

Definition

```lean
def nx_inf_valid (K : X → X → X → Prop) (S : X → Prop) (y : X) (F : X × X → X) :=
  ∀ i, nx_inf_old K S i →
    (∀ z, Growth.Step K S z → F i ≠ z) ∧
    (∀ j, nx_inf_old K S j → F i = F j → i=j) ∧
    ∃ a b, K (F i) y a ∧ K y (F i) b ∧ SameProbes (Links K) i.1 i.2 a b
```

## ReturnNextInfiniteStep

### [nx_inf_chain](ReturnNextInfiniteStep.lean#L78)

Theorem

```lean
theorem nx_inf_chain (r : ReturnsAt K e f o) (test : sy_table K)
    (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (schedule : Nat → X) (fs : Batch S) (live : ∃ z, S z) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ n,
      Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ A (n+1) (schedule n)
```

### [nx_inf_step](ReturnNextInfiniteStep.lean#L39)

Theorem

```lean
theorem nx_inf_step (r : ReturnsAt K e f o) (test : sy_table K)
    (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (fs : Batch S) (live : ∃ z, S z) (p : X) :
    cl_larger K S (nx_inf_next K C S p) ∧ nx_inf_next K C S p p
```

## ReturnNextInfiniteCodes

### [nx_inf_codes_of](ReturnNextInfiniteCodes.lean#L64)

Theorem

```lean
theorem nx_inf_codes_of (put : Nat → X) (onto : ∀ x, ∃ n, put n=x)
    (key : X × X → Nat) (get : Nat → X × X) (back : ∀ x, get (key x)=x)
    (unpack : Nat → Nat × Nat) (both : ∀ a b, ∃ n, unpack n = (a,b)) :
    ∃ C, nx_inf_codes X C
```

### [nx_inf_prefix](ReturnNextInfiniteCodes.lean#L37)

Theorem

```lean
theorem nx_inf_prefix (unpack : Nat → Nat × Nat)
    (onto : ∀ a b, ∃ n, unpack n = (a,b)) :
    ∃ read : Nat → Nat → Nat, ∀ m (P : Nat → Nat → Prop),
      (∀ i, ∃ j, P i j) → ∃ n, ∀ i, i<m → P i (read n i)
```

## ReturnNextInfiniteCover

### [nx_inf_capture](ReturnNextInfiniteCover.lean#L96)

Theorem

```lean
theorem nx_inf_capture (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (grow : ∀ n, cl_larger K (A n) (A (n+1))) (fs : Batch S) :
    ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x
```

### [nx_inf_iff](ReturnNextInfiniteCover.lean#L65)

Theorem

```lean
theorem nx_inf_iff (r : ReturnsAt K e f o)
    (put : Nat → X) (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ A : Nat → X → Prop, A 0=S ∧ (∀ x, ∃ n, A n x) ∧
        ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))
```

### [nx_inf_packing](ReturnNextInfiniteCover.lean#L37)

Theorem

```lean
theorem nx_inf_packing :
    ∃ (pack : Nat → Nat → Nat) (unpack : Nat → Nat × Nat),
      ∀ a b, unpack (pack a b) = (a,b)
```

## ReturnNextPrepare

### [nx_finite](ReturnNextPrepare.lean#L42)

Theorem

```lean
theorem nx_finite (du : Partners K L e f o) (fs : Batch S) : Batch (nx_labels K L S)
```

### [nx_labels](ReturnNextPrepare.lean#L39)

Definition

```lean
def nx_labels (K L : X → X → X → Prop) (S : X → Prop) (z : X) :=
  cl_emits K S z ∨ cl_emits L S z
```

### [nx_prepare](ReturnNextPrepare.lean#L61)

Definition

```lean
def nx_prepare (K L : X → X → X → Prop) (e : X) (put : Nat → X) (S : X → Prop) (x : X) :=
  (S x ∨ x=e) ∨ ∃ d, nx_labels K L S d ∧ ∃ n, K (put n) e d ∧
    (∀ m, K (put m) e d → n ≤ m) ∧ put n=x
```

### [nx_prepared](ReturnNextPrepare.lean#L65)

Theorem

```lean
theorem nx_prepared (du : Partners K L e f o) (onto : ∀ x, ∃ n, put n=x) (fs : Batch S) :
    Batch (nx_prepare K L e put S) ∧
    ∀ d, nx_labels K L S d → cl_emits K (nx_prepare K L e put S) d
```

## ReturnNextStage

### [nx_from_history](ReturnNextStage.lean#L73)

Theorem

```lean
theorem nx_from_history (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (step : ∀ n, nx_stage K L (A n) (A (n+1))) : nx_return K L
```

### [nx_install](ReturnNextStage.lean#L55)

Theorem

```lean
theorem nx_install (du : Partners K L e f o)
    (old : ∀ x, S x → U x) (inc : ∀ d, nx_labels K L S d → cl_emits K U d)
    (h : cl_larger K U V) (sub : ∀ x, V x → T x) : nx_stage K L S T
```

### [nx_larger](ReturnNextStage.lean#L47)

Theorem

```lean
theorem nx_larger (h : cl_larger K S U) (fv : Batch V) :
    cl_larger K S (fun x => U x ∨ V x)
```

### [nx_stage](ReturnNextStage.lean#L40)

Definition

```lean
def nx_stage (K L : X → X → X → Prop) (S T : X → Prop) :=
  (∀ x, S x ∨ nx_labels K L S x → T x) ∧
    ∀ x y, nx_labels K L S x → nx_labels K L S y →
      ∃ a b u v, T a ∧ T b ∧ T u ∧ T v ∧
        ((K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
        nx_echo K x y u v ∧ nx_echo L x y u v
```

## ReturnNextFinite

### [nx_enlarge](ReturnNextFinite.lean#L39)

Theorem

```lean
theorem nx_enlarge (du : Partners K L e f o) (fs : Batch S) :
    ∃ U, Batch U ∧ U e ∧ (∀ x, S x → U x) ∧
      ∀ d, nx_labels K L S d → cl_emits K U d
```

### [nx_extend](ReturnNextFinite.lean#L65)

Theorem

```lean
theorem nx_extend (du : Partners K L e f o) (h : nx_return K L)
    (fs : Batch S) (live : ∃ z, S z) :
    ∃ T, cl_larger K S T ∧ nx_stage K L S T
```

### [nx_four](ReturnNextFinite.lean#L76)

Theorem

```lean
theorem nx_four (grow : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) :
    nx_return K L
```

## ReturnNextRun

### [nx_advance](ReturnNextRun.lean#L43)

Theorem

```lean
theorem nx_advance (du : Partners K L e f o) (h : nx_return K L)
    (onto : ∀ x, ∃ n, put n=x) (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (fs : Batch S) (live : ∃ z, S z) (p : X) :
    let T := nx_next K L e put C S p
    cl_larger K S T ∧ nx_stage K L S T ∧ T p
```

### [nx_next](ReturnNextRun.lean#L39)

Definition

```lean
def nx_next (K L : X → X → X → Prop) (e : X) (put : Nat → X)
    (C : Nat → X × X → X) (S : X → Prop) (p x : X) :=
  nx_inf_next K C S p x ∨ nx_inf_next K C (nx_prepare K L e put S) p x
```

### [nx_run](ReturnNextRun.lean#L58)

Theorem

```lean
theorem nx_run (du : Partners K L e f o) (h : nx_return K L)
    (idx : X → Nat) (back : ∀ x, put (idx x)=x) (fs : Batch S) (live : ∃ z, S z) :
    ∃ A : Nat → X → Prop, A 0=S ∧ (∀ x, ∃ n, A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1))
```

## ReturnNextBridge

### [nx_exact](ReturnNextBridge.lean#L49)

Theorem

```lean
theorem nx_exact :
    cl_datum K ↔ ∃ L e f o, Partners K L e f o ∧ nx_return K L
```

### [nx_exhaust](ReturnNextBridge.lean#L85)

Theorem

```lean
theorem nx_exhaust (du : Partners K L e f o) (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    nx_return K L ↔ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
      ∀ n, Batch (A n) ∧ nx_stage K L (A n) (A (n+1))
```

### [nx_local](ReturnNextBridge.lean#L66)

Theorem

```lean
theorem nx_local (du : Partners K L e f o) :
    nx_return K L ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T
```

### [nx_marked](ReturnNextBridge.lean#L44)

Theorem

```lean
theorem nx_marked (du : Partners K L e f o) :
    nx_return K L ↔ cl_datum K
```

### [nx_partner](ReturnNextBridge.lean#L39)

Theorem

```lean
theorem nx_partner (r : ReturnsAt K e f o) :
    Partners K (Dual (Links K) e false) e f o
```

### [nx_repeat](ReturnNextBridge.lean#L60)

Theorem

```lean
theorem nx_repeat (du : Partners K L e f o) :
    nx_return K L ↔ nx_cubic_repeat K e
```

### [nx_strengthen](ReturnNextBridge.lean#L73)

Theorem

```lean
theorem nx_strengthen (du : Partners K L e f o)
    (grow : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) :
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T ∧ nx_stage K L S T) ∧
    (∃ D, ordered_products (datum_returns_at du.1).spine D) ∧
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnNextInfiniteEntry

### [nx_inf_example](ReturnNextInfiniteEntry.lean#L37)

Theorem

```lean
theorem nx_inf_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o b i j : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ nx_return K L ∧
      (∀ m, fold_record K m (nx_return K L ∧ nx_return L K)) ∧
      sy_table K ∧ i≠j ∧ Cycle.OrthogonalOutputs K i j ∧
      ¬ SameRow (Links K) b e ∧ (∀ z, A 0 z ↔ z=e ∨ z=b) ∧
      (∀ a c d, A 0 a → A 0 c → K a c d → K c a d) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ∃ x y, A (n+1) x ∧ A (n+1) y ∧ A (n+1) i ∧ A (n+1) j ∧
          (∀ z, Growth.Step K (A n) z → ¬ SameRow (Links K) x z) ∧
          ((K x y i ∧ K y x j) ∨ (K x y j ∧ K y x i))
```

## ReturnNextEntry

### [nx_anchor](ReturnNextEntry.lean#L40)

Theorem

```lean
theorem nx_anchor (du : Partners K L e f o) (nh : ¬ Origin (Links K) h) :
    nx_return K L ↔
      ∀ x d t, ¬ SameRow (Links K) x h → K x h d → K h x d → K h h t →
        ∃ u v, (∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
          nx_echo K d t u v ∧ nx_echo L d t u v
```

### [nx_fold](ReturnNextEntry.lean#L56)

Theorem

```lean
theorem nx_fold (du : Partners K L e f o) (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (nx_return K L) ∧ R (nx_return L K) ∧
      R (nx_return K L ↔ cl_datum K) ∧
      R (nx_return K L ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [nx_gap](ReturnNextEntry.lean#L75)

Theorem

```lean
theorem nx_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      ¬ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
        ∀ n, nx_stage K L (A n) (A (n+1))
```
