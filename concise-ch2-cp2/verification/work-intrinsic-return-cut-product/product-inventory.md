# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [product-audit.json](product-audit.json).

## ReturnProdBase

### [pm_raw](ReturnProdBase.lean#L48)

Definition

```lean
def pm_raw (Q : X → X → Prop) (e f o : X) (U V : X → Prop) (z : X) :=
  ∃ x y, U x ∧ NormBelow Q e f o x ∧ V y ∧ NormBelow Q e f o y ∧ Times Q e f x y z
```

### [pm_mul](ReturnProdBase.lean#L51)

Definition

```lean
def pm_mul (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  mc_hull Q e f (pm_raw Q e f o U V)
```

### [pm_live](ReturnProdBase.lean#L55)

Definition

```lean
def pm_live (Q : X → X → Prop) (e o : X) (U : X → Prop) :=
  ∃ x, U x ∧ NormLess Q e o x
```

### [pm_nonneg](ReturnProdBase.lean#L58)

Theorem

```lean
theorem pm_nonneg (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) : NormBelow Q e f o z
```

### [pm_mono](ReturnProdBase.lean#L63)

Theorem

```lean
theorem pm_mono (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xa : NormBelow Q e f x a) (yb : NormBelow Q e f y b)
    (xy : Times Q e f x y z) (ab : Times Q e f a b c) : NormBelow Q e f z c
```

### [pm_fixed](ReturnProdBase.lean#L74)

Theorem

```lean
theorem pm_fixed (s : Start Q e f o) (z : X) (raw : pm_raw Q e f o U V z) :
    Adjoint Q e f z z
```

### [pm_intro](ReturnProdBase.lean#L79)

Theorem

```lean
theorem pm_intro (s : Start Q e f o) (ux : U x) (ox : NormBelow Q e f o x)
    (vy : V y) (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) :
    pm_mul Q e f o U V z
```

### [pm_bound](ReturnProdBase.lean#L85)

Theorem

```lean
theorem pm_bound (s : Start Q e f o) (ua : lub_upper Q e f U a) (vb : lub_upper Q e f V b)
    (ab : Times Q e f a b c) : lub_upper Q e f (pm_raw Q e f o U V) c
```

### [pm_pos](ReturnProdBase.lean#L91)

Theorem

```lean
theorem pm_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_pos Q e f o (pm_mul Q e f o U V)
```

## ReturnProdBasic

### [pm_zero_pos](ReturnProdBasic.lean#L48)

Theorem

```lean
theorem pm_zero_pos (s : Start Q e f o) : mc_pos Q e f o (mc_point Q e f o)
```

### [pm_unit_pos](ReturnProdBasic.lean#L51)

Theorem

```lean
theorem pm_unit_pos (s : Start Q e f o) : mc_pos Q e f o (mc_point Q e f e)
```

### [pm_sum_pos](ReturnProdBasic.lean#L54)

Theorem

```lean
theorem pm_sum_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_pos Q e f o (mc_sum Q e f U V)
```

### [pm_sub](ReturnProdBasic.lean#L60)

Theorem

```lean
theorem pm_sub (i : ∀ x, U x → W x) (j : ∀ y, V y → Z y) :
    ∀ x, pm_mul Q e f o U V x → pm_mul Q e f o W Z x
```

### [pm_congr](ReturnProdBasic.lean#L67)

Theorem

```lean
theorem pm_congr (i : ∀ x, U x ↔ W x) (j : ∀ y, V y ↔ Z y) (x : X) :
    pm_mul Q e f o U V x ↔ pm_mul Q e f o W Z x
```

### [pm_point](ReturnProdBasic.lean#L72)

Theorem

```lean
theorem pm_point (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) :
    pm_mul Q e f o (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t
```

### [pm_one](ReturnProdBasic.lean#L84)

Theorem

```lean
theorem pm_one (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    pm_mul Q e f o U (mc_point Q e f e) x ↔ U x
```

## ReturnProdWitness

### [pm_witness](ReturnProdWitness.lean#L50)

Theorem

```lean
theorem pm_witness (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (unit : pm_mul Q e f o U V e) : pm_live Q e o U
```

### [pm_zero_iff](ReturnProdWitness.lean#L69)

Theorem

```lean
theorem pm_zero_iff (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    (∀ x, U x ↔ mc_point Q e f o x) ↔ ¬ pm_live Q e o U
```

## ReturnProdAssoc

### [pm_comm](ReturnProdAssoc.lean#L48)

Theorem

```lean
theorem pm_comm (s : Start Q e f o) :
    pm_mul Q e f o U V x ↔ pm_mul Q e f o V U x
```

### [pm_residual_signed](ReturnProdAssoc.lean#L63)

Theorem

```lean
theorem pm_residual_signed (s : Start Q e f o)
    (sign : ∀ a, U a → NormBelow Q e f o a ∨ NormBelow Q e f a o)
    (pop : U o) (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b)
```

### [pm_residual](ReturnProdAssoc.lean#L90)

Theorem

```lean
theorem pm_residual (h : rf_law Q e o) (s : Start Q e f o)
    (fixed : ∀ x, U x → Adjoint Q e f x x) (pop : U o)
    (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b)
```

### [pm_residual_raw](ReturnProdAssoc.lean#L100)

Theorem

```lean
theorem pm_residual_raw (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, pm_mul Q e f o U V x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, pm_raw Q e f o U V x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b)
```

### [pm_assoc](ReturnProdAssoc.lean#L114)

Theorem

```lean
theorem pm_assoc (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) :
    pm_mul Q e f o (pm_mul Q e f o U V) W x ↔
      pm_mul Q e f o U (pm_mul Q e f o V W) x
```

## ReturnProdDistRaw

### [pm_dist_factor](ReturnProdDistRaw.lean#L50)

Theorem

```lean
theorem pm_dist_factor (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (ux : U x) (wy : W y) (oy : NormBelow Q e f o y)
    (xy : Times Q e f x y z) : pm_mul Q e f o U W z
```

### [pm_dist_join](ReturnProdDistRaw.lean#L63)

Theorem

```lean
theorem pm_dist_join (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (ua : pm_raw Q e f o U W a) (vb : pm_raw Q e f o V W b)
    (ab : Plus Q e f a b c) :
    ∃ z, pm_raw Q e f o (mc_sum Q e f U V) W z ∧ NormBelow Q e f c z
```

### [pm_dist_backward](ReturnProdDistRaw.lean#L93)

Theorem

```lean
theorem pm_dist_backward (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (sum : mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V W) x) :
    pm_mul Q e f o (mc_sum Q e f U V) W x
```

## ReturnProdDist

### [pm_distrib](ReturnProdDist.lean#L53)

Theorem

```lean
theorem pm_distrib (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W) :
    pm_mul Q e f o (mc_sum Q e f U V) W x ↔
      mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V W) x
```

## ReturnProdInverse

### [pm_reciprocal](ReturnProdInverse.lean#L48)

Definition

```lean
def pm_reciprocal (Q : X → X → Prop) (e f o : X) (U : X → Prop) (y : X) :=
  Adjoint Q e f y y ∧
    ∀ x t, U x → NormLess Q e o x → Times Q e f x t e → NormBelow Q e f y t
```

### [pm_recip_zero](ReturnProdInverse.lean#L52)

Theorem

```lean
theorem pm_recip_zero (s : Start Q e f o) : pm_reciprocal Q e f o U o
```

### [pm_recip_bound](ReturnProdInverse.lean#L55)

Theorem

```lean
theorem pm_recip_bound (s : Start Q e f o) (ux : U x)
    (ox : NormLess Q e o x) (xt : Times Q e f x t e) :
    lub_upper Q e f (pm_reciprocal Q e f o U) t
```

### [pm_recip_pos](ReturnProdInverse.lean#L61)

Theorem

```lean
theorem pm_recip_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    mc_pos Q e f o (pm_reciprocal Q e f o U)
```

### [pm_recip_member](ReturnProdInverse.lean#L74)

Theorem

```lean
theorem pm_recip_member (s : Start Q e f o) (live : pm_live Q e o U)
    (ua : lub_upper Q e f U a) :
    ∃ y, Times Q e f a y e ∧ pm_reciprocal Q e f o U y ∧ NormLess Q e o y
```

### [pm_recip_live](ReturnProdInverse.lean#L85)

Theorem

```lean
theorem pm_recip_live (s : Start Q e f o) (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_live Q e o (pm_reciprocal Q e f o U)
```

### [pm_recip_unit](ReturnProdInverse.lean#L91)

Theorem

```lean
theorem pm_recip_unit (s : Start Q e f o) :
    lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) e
```

### [pm_recip_scale](ReturnProdInverse.lean#L108)

Theorem

```lean
theorem pm_recip_scale (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b)
    (ua : lub_upper Q e f U a) (ba : Times Q e f b a c) : lub_upper Q e f U c
```

### [pm_recip_least](ReturnProdInverse.lean#L132)

Theorem

```lean
theorem pm_recip_least (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b) :
    NormBelow Q e f e b
```

### [pm_recip_exact](ReturnProdInverse.lean#L158)

Theorem

```lean
theorem pm_recip_exact (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_mul Q e f o U (pm_reciprocal Q e f o U) z ↔ mc_point Q e f e z
```

### [pm_inverse](ReturnProdInverse.lean#L167)

Theorem

```lean
theorem pm_inverse (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    ∃ V, mc_pos Q e f o V ∧ pm_live Q e o V ∧
      ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z
```

## ReturnProdCube

### [pm_cube_bound](ReturnProdCube.lean#L51)

Theorem

```lean
theorem pm_cube_bound (s : Start Q e f o) (ua : lub_upper Q e f U a)
    (vb : lub_upper Q e f V b) (ab : Times Q e f a b c) :
    lub_upper Q e f (pm_mul Q e f o U V) c
```

### [pm_square_test](ReturnProdCube.lean#L58)

Theorem

```lean
theorem pm_square_test (s : Start Q e f o) (u : mc_pos Q e f o U)
    (ox : NormBelow Q e f o x) (xx : Times Q e f x x a) :
    U x ↔ pm_mul Q e f o U U a
```

### [pm_cube](ReturnProdCube.lean#L74)

Theorem

```lean
theorem pm_cube (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    mc_cubes Q e f o U (pm_mul Q e f o (pm_mul Q e f o U U) U)
```

### [pm_cube_iff](ReturnProdCube.lean#L90)

Theorem

```lean
theorem pm_cube_iff (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_cubes Q e f o U V ↔ ∀ x, pm_mul Q e f o (pm_mul Q e f o U U) U x ↔ V x
```

## ReturnProdSquare

### [pm_sqrt_le](ReturnProdSquare.lean#L50)

Theorem

```lean
theorem pm_sqrt_le (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (sub : ∀ a, pm_mul Q e f o U U a → pm_mul Q e f o V V a) :
    ∀ x, U x → V x
```

### [pm_sqrt](ReturnProdSquare.lean#L64)

Theorem

```lean
theorem pm_sqrt (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    ∃ W, mc_pos Q e f o W ∧ (∀ x, pm_mul Q e f o W W x ↔ U x) ∧
      ∀ V, mc_pos Q e f o V → (∀ x, pm_mul Q e f o V V x ↔ U x) → ∀ x, V x ↔ W x
```

## ReturnProdLogic

### [pm_binary_pos](ReturnProdLogic.lean#L50)

Theorem

```lean
theorem pm_binary_pos (s : Start Q e f o) (P : Prop) :
    mc_pos Q e f o (mc_hull Q e f (lub_binary o e P))
```

### [pm_binary_zero](ReturnProdLogic.lean#L61)

Theorem

```lean
theorem pm_binary_zero (s : Start Q e f o) (P : Prop) :
    (∀ x, mc_hull Q e f (lub_binary o e P) x ↔ mc_point Q e f o x) ↔ ¬ P
```

### [pm_zero_cost](ReturnProdLogic.lean#L77)

Theorem

```lean
theorem pm_zero_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_pos Q e f o U →
      ((∀ x, U x ↔ mc_point Q e f o x) ∨ ¬ (∀ x, U x ↔ mc_point Q e f o x))) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [pm_member_stable](ReturnProdLogic.lean#L93)

Theorem

```lean
theorem pm_member_stable (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_state Q e f U) (fx : Adjoint Q e f x x) (nn : ¬ ¬ U x) : U x
```

### [pm_reverse_sub](ReturnProdLogic.lean#L102)

Theorem

```lean
theorem pm_reverse_sub (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_state Q e f U) (v : mc_state Q e f V)
    (no : ¬ (∀ x, U x → V x)) : ∀ x, V x → U x
```

### [pm_total_cost](ReturnProdLogic.lean#L117)

Theorem

```lean
theorem pm_total_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_pos Q e f o U → mc_pos Q e f o V →
      (∀ x, U x → V x) ∨ ∀ x, V x → U x) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnProdApart

### [pm_monotone_search](ReturnProdApart.lean#L54)

Definition

```lean
def pm_monotone_search : Prop :=
  ∀ P : Nat → Prop, (∀ n m, n ≤ m → P n → P m) → (∀ n, ¬ ¬ P n → P n) →
    ¬ ¬ (∃ n, P n) → ∃ n, P n
```

### [pm_apart_scale](ReturnProdApart.lean#L61)

Theorem

```lean
theorem pm_apart_scale (s : Start Q e f o) (bd : hr_bounded Q e f) :
    ∃ A : Nat → X → Prop, lim_sequence A ∧
      (∀ n x, A n x → NormLess Q e o x) ∧
      (∀ n m x y, n ≤ m → A n x → A m y → NormBelow Q e f y x) ∧
      ∀ d, NormLess Q e o d → ∃ n x, A n x ∧ NormLess Q e x d
```

### [pm_live_cost](ReturnProdApart.lean#L101)

Theorem

```lean
theorem pm_live_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_pos Q e f o U → ¬ ¬ pm_live Q e o U → pm_live Q e o U) ↔
      pm_monotone_search
```

### [pm_search_iff](ReturnProdApart.lean#L166)

Theorem

```lean
theorem pm_search_iff : pm_monotone_search ↔
    ∀ P : Nat → Prop, ¬ ¬ (∃ n, P n) → ∃ n, ¬ ¬ (∃ i, i ≤ n ∧ P i)
```

### [pm_inverse_cost](ReturnProdApart.lean#L182)

Theorem

```lean
theorem pm_inverse_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_pos Q e f o U → ¬ (∀ x, U x ↔ mc_point Q e f o x) →
      ∃ V, mc_pos Q e f o V ∧ ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z) ↔
    pm_monotone_search
```

## ReturnProdTwin

### [pm_probes](ReturnProdTwin.lean#L49)

Theorem

```lean
theorem pm_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    {V : X → Prop} (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    lub_upper Q e f (pm_mul Q e f o U V) d ↔
      lub_upper Q e f (pm_raw Q e f o (fun x => cb_constructible Q e f o x ∧ U x)
        (fun y => cb_constructible Q e f o y ∧ V y)) d
```

### [pm_twin_forward](ReturnProdTwin.lean#L75)

Theorem

```lean
theorem pm_twin_forward (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (w : mc_twin T U V) (z : mc_twin T A B) (xi : T x I) (px : pm_mul Q e f o U A x) :
    pm_mul R E F O V B I
```

### [pm_twin](ReturnProdTwin.lean#L100)

Theorem

```lean
theorem pm_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    mc_twin T (pm_mul Q e f o U A) (pm_mul R E F O V B)
```

## ReturnProdCancel

### [pm_undo](ReturnProdCancel.lean#L50)

Theorem

```lean
theorem pm_undo (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (inv : ∀ z, pm_mul Q e f o U W z ↔ mc_point Q e f e z) :
    pm_mul Q e f o W (pm_mul Q e f o U V) x ↔ V x
```

### [pm_cancel](ReturnProdCancel.lean#L59)

Theorem

```lean
theorem pm_cancel (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (live : pm_live Q e o U) :
    (∀ x, pm_mul Q e f o U V x → pm_mul Q e f o U W x) ↔ ∀ x, V x → W x
```

### [pm_unique](ReturnProdCancel.lean#L69)

Theorem

```lean
theorem pm_unique (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x)
    (j : ∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) :
    ∀ x, V x ↔ W x
```

### [pm_inverse_iff](ReturnProdCancel.lean#L80)

Theorem

```lean
theorem pm_inverse_iff (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) :
    pm_live Q e o U ↔ ∃ V, mc_pos Q e f o V ∧
      (∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z) ∧
      (∀ z, pm_mul Q e f o V U z ↔ mc_point Q e f e z) ∧
      ∀ W, mc_pos Q e f o W → (∀ z, pm_mul Q e f o U W z ↔ mc_point Q e f e z) →
        ∀ z, W z ↔ V z
```

## ReturnProdPrincipal

### [pm_inv_principal](ReturnProdPrincipal.lean#L51)

Theorem

```lean
theorem pm_inv_principal (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x)
    (real : mc_real Q e f U) : mc_real Q e f V
```

### [pm_inv_real](ReturnProdPrincipal.lean#L67)

Theorem

```lean
theorem pm_inv_real (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) :
    mc_real Q e f U ↔ mc_real Q e f V
```

## ReturnProdShift

### [pm_sum_sub](ReturnProdShift.lean#L48)

Theorem

```lean
theorem pm_sum_sub (i : ∀ x, U x → W x) (j : ∀ y, V y → Z y) :
    ∀ x, mc_sum Q e f U V x → mc_sum Q e f W Z x
```

### [pm_sum_congr](ReturnProdShift.lean#L55)

Theorem

```lean
theorem pm_sum_congr (i : ∀ x, U x ↔ W x) (j : ∀ y, V y ↔ Z y) (x : X) :
    mc_sum Q e f U V x ↔ mc_sum Q e f W Z x
```

### [pm_unshift](ReturnProdShift.lean#L61)

Theorem

```lean
theorem pm_unshift (s : Start Q e f o) (p : mc_state Q e f P)
    (u : mc_state Q e f U) (v : mc_state Q e f V)
    (inv : ∀ z, mc_sum Q e f P U z ↔ mc_point Q e f o z) (x : X) :
    mc_sum Q e f P (mc_sum Q e f U V) x ↔ V x
```

### [pm_shift](ReturnProdShift.lean#L70)

Theorem

```lean
theorem pm_shift (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (i : ∀ x, V x → U x) :
    ∃ A, mc_pos Q e f o A ∧ ∀ x, mc_sum Q e f V A x ↔ U x
```

### [pm_sum_cancel](ReturnProdShift.lean#L79)

Theorem

```lean
theorem pm_sum_cancel (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (eq : ∀ x, mc_sum Q e f U V x ↔ mc_sum Q e f U W x) : ∀ x, V x ↔ W x
```

### [pm_sum_real](ReturnProdShift.lean#L88)

Theorem

```lean
theorem pm_sum_real (s : Start Q e f o) (ru : mc_real Q e f U) (rv : mc_real Q e f V)
    (eq : ∀ x, mc_sum Q e f U V x ↔ W x) : mc_real Q e f W
```

### [pm_shift_real](ReturnProdShift.lean#L100)

Theorem

```lean
theorem pm_shift_real (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (ru : mc_real Q e f U) (eq : ∀ x, mc_sum Q e f U V x ↔ W x) :
    mc_real Q e f W ↔ mc_real Q e f V
```

## ReturnProdRadius

### [pm_third](ReturnProdRadius.lean#L49)

Definition

```lean
def pm_third (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  pm_mul Q e f o (pm_mul Q e f o U U) U
```

### [pm_zero_mul](ReturnProdRadius.lean#L52)

Theorem

```lean
theorem pm_zero_mul (s : Start Q e f o) (u : mc_pos Q e f o U) :
    pm_mul Q e f o U (mc_point Q e f o) x ↔ mc_point Q e f o x
```

### [pm_third_pos](ReturnProdRadius.lean#L61)

Theorem

```lean
theorem pm_third_pos (s : Start Q e f o) (u : mc_pos Q e f o U) :
    mc_pos Q e f o (pm_third Q e f o U)
```

### [pm_absorb](ReturnProdRadius.lean#L64)

Theorem

```lean
theorem pm_absorb (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z)
    (inv : ∀ t, pm_mul Q e f o W Z t ↔ mc_point Q e f e t) :
    pm_mul Q e f o (pm_mul Q e f o U W) (pm_mul Q e f o V Z) x ↔ pm_mul Q e f o U V x
```

### [pm_third_inv](ReturnProdRadius.lean#L76)

Theorem

```lean
theorem pm_third_inv (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (inv : ∀ t, pm_mul Q e f o U V t ↔ mc_point Q e f e t) :
    ∀ x, pm_mul Q e f o (pm_third Q e f o U) (pm_third Q e f o V) x ↔ mc_point Q e f e x
```

### [pm_cross_unit](ReturnProdRadius.lean#L83)

Theorem

```lean
theorem pm_cross_unit (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (inv : ∀ t, pm_mul Q e f o U V t ↔ mc_point Q e f e t) :
    U e ↔ ∀ x, V x → mc_point Q e f e x
```

### [pm_unit_cube](ReturnProdRadius.lean#L96)

Theorem

```lean
theorem pm_unit_cube (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    U e ↔ pm_third Q e f o U e
```

### [pm_channels](ReturnProdRadius.lean#L104)

Definition

```lean
def pm_channels (Q : X → X → Prop) (e f o : X) (V U W A B : X → Prop) :=
  mc_pos Q e f o V ∧ mc_pos Q e f o U ∧ mc_pos Q e f o W ∧
  mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ pm_live Q e o W ∧
  (∀ x, mc_sum Q e f (mc_point Q e f e) A x ↔ U x) ∧
  (∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x) ∧
  (∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) ∧
  (∀ x, pm_third Q e f o U x ↔ V x) ∧
  (∀ x, pm_mul Q e f o (pm_third Q e f o W) V x ↔ mc_point Q e f e x)
```

## ReturnProdChannels

### [pm_sum_above](ReturnProdChannels.lean#L50)

Theorem

```lean
theorem pm_sum_above (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    ∀ x, U x → mc_sum Q e f U V x
```

### [pm_make](ReturnProdChannels.lean#L57)

Theorem

```lean
theorem pm_make (h : rf_law Q e o) (s : Start Q e f o)
    (v : mc_pos Q e f o V) (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (a : mc_pos Q e f o A) (b : mc_pos Q e f o B)
    (i : ∀ x, mc_sum Q e f (mc_point Q e f e) A x ↔ U x)
    (j : ∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x)
    (r : ∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x)
    (c : ∀ x, pm_third Q e f o U x ↔ V x) : pm_channels Q e f o V U W A B
```

### [pm_from_root](ReturnProdChannels.lean#L69)

Theorem

```lean
theorem pm_from_root (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (v : mc_pos Q e f o V) (ve : V e) (u : mc_pos Q e f o U)
    (c : mc_cubes Q e f o U V) : ∃ W A B, pm_channels Q e f o V U W A B
```

### [pm_range](ReturnProdChannels.lean#L79)

Theorem

```lean
theorem pm_range (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ U W A B, pm_channels Q e f o V U W A B) ↔ mc_pos Q e f o V ∧ V e
```

### [pm_compact](ReturnProdChannels.lean#L90)

Theorem

```lean
theorem pm_compact (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W B, pm_channels Q e f o V U W A B) ↔ mc_pos Q e f o A
```

### [pm_interior](ReturnProdChannels.lean#L101)

Theorem

```lean
theorem pm_interior (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W A, pm_channels Q e f o V U W A B) ↔
      mc_pos Q e f o B ∧ ∃ W, mc_pos Q e f o W ∧ pm_live Q e o W ∧
        ∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x
```

## ReturnProdBoundary

### [pm_boundary](ReturnProdBoundary.lean#L51)

Theorem

```lean
theorem pm_boundary (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W A, pm_channels Q e f o V U W A B) ↔
      mc_pos Q e f o B ∧ ∃ y, lub_upper Q e f B y ∧ NormLess Q e y e
```

## ReturnProdUnique

### [pm_radii_unique](ReturnProdUnique.lean#L48)

Theorem

```lean
theorem pm_radii_unique (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) (q : pm_channels Q e f o V U₁ W₁ A₁ B₁) :
    (∀ x, U x ↔ U₁ x) ∧ (∀ x, W x ↔ W₁ x) ∧
    (∀ x, A x ↔ A₁ x) ∧ ∀ x, B x ↔ B₁ x
```

### [pm_radii_real](ReturnProdUnique.lean#L64)

Theorem

```lean
theorem pm_radii_real (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) :
    (mc_real Q e f U ↔ mc_real Q e f W) ∧
    (mc_real Q e f U ↔ mc_real Q e f A) ∧ (mc_real Q e f U ↔ mc_real Q e f B)
```

### [pm_native](ReturnProdUnique.lean#L78)

Theorem

```lean
theorem pm_native (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (bd : hr_bounded (Links K) e f) (ed : NormBelow (Links K) e f e d) :
    ∃ U W A B, pm_channels (Links K) e f o (mc_point (Links K) e f d) U W A B ∧
      (mc_real (Links K) e f A ↔ ∃ x, K x x d) ∧
      (mc_real (Links K) e f B ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d)
```

## ReturnProdMatch

### [pm_match_eq](ReturnProdMatch.lean#L52)

Theorem

```lean
theorem pm_match_eq (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) (a : mc_state R E F A') (b : mc_state R E F B')
    (left : mc_twin T U A') (right : mc_twin T U B') : ∀ y, A' y ↔ B' y
```

### [pm_match_sum](ReturnProdMatch.lean#L62)

Theorem

```lean
theorem pm_match_sum (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (u : mc_pos Q e f o U) (u' : mc_pos R E F O U')
    (a : mc_pos Q e f o A) (a' : mc_pos R E F O A')
    (same : mc_twin T U U')
    (total : mc_twin T (mc_sum Q e f U A) (mc_sum R E F U' A')) : mc_twin T A A'
```

### [pm_match](ReturnProdMatch.lean#L80)

Theorem

```lean
theorem pm_match (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (p : pm_channels Q e f o V U W A B) (q : pm_channels R E F O V' U' W' A' B')
    (twin : mc_twin T V V') :
    mc_twin T U U' ∧ mc_twin T W W' ∧ mc_twin T A A' ∧ mc_twin T B B'
```

## ReturnProdPair

### [pm_pair](ReturnProdPair.lean#L49)

Theorem

```lean
theorem pm_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (S' : Nat → Y → Prop)
      (G T : X → Y → Prop) (U W A B : X → Prop) (U' W' A' B' : Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O S' ∧
      gp_copy (Links K) e C D E G ∧ ¬ (∀ y, ∃ x, G x y) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧ G d b ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ T d b ∧
      pm_channels (Links K) e f o (mc_point (Links K) e f d) U W A B ∧
      pm_channels (Links C) E F O (mc_point (Links C) E F b) U' W' A' B' ∧
      mc_twin T U U' ∧ mc_twin T W W' ∧ mc_twin T A A' ∧ mc_twin T B B' ∧
      ¬ mc_real (Links K) e f A ∧ ¬ mc_real (Links K) e f B ∧
      mc_real (Links C) E F A' ∧ mc_real (Links C) E F B' ∧
      ¬ (∃ x, K x x d) ∧ ¬ (∃ x, UnitInterior (Links K) x ∧ L x x d) ∧
      (∃ y, C y y b) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y b) ∧
      (∀ y, (C y y b ∨ D y y b) → ¬ ∃ x, G x y)
```

## ReturnProdWindow

### [pm_unscale](ReturnProdWindow.lean#L51)

Theorem

```lean
theorem pm_unscale (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U)
    (oy : NormLess Q e o y)
    (r : mc_real Q e f (pm_mul Q e f o (mc_point Q e f y) U)) :
    mc_real Q e f U
```

### [pm_fit](ReturnProdWindow.lean#L71)

Theorem

```lean
theorem pm_fit (h : rf_law Q e o) (s : Start Q e f o) (oy : NormLess Q e o y)
    (u : mc_pos Q e f o U) :
    ∃ B, mc_pos Q e f o B ∧ lub_upper Q e f B y ∧ (mc_real Q e f B → mc_real Q e f U)
```

### [pm_window](ReturnProdWindow.lean#L99)

Theorem

```lean
theorem pm_window (h : rf_law Q e o) (s : Start Q e f o) (oy : NormLess Q e o y) :
    (∀ B, mc_pos Q e f o B → lub_upper Q e f B y → mc_real Q e f B) ↔
    (∀ A, mc_pos Q e f o A → mc_real Q e f A)
```

### [pm_open_complete](ReturnProdWindow.lean#L107)

Theorem

```lean
theorem pm_open_complete (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ B, mc_pos Q e f o B → (∃ y, lub_upper Q e f B y ∧ NormLess Q e y e) →
      mc_real Q e f B) ↔ (∀ A, mc_pos Q e f o A → mc_real Q e f A)
```

### [pm_window_cost](ReturnProdWindow.lean#L114)

Theorem

```lean
theorem pm_window_cost (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (oy : NormLess (Links K) e o y) :
    (∀ B, mc_pos (Links K) e f o B → lub_upper (Links K) e f B y → mc_real (Links K) e f B)
      ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnProdGap

### [pm_ratio](ReturnProdGap.lean#L51)

Theorem

```lean
theorem pm_ratio (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) :
    (∀ x, B x ↔ pm_mul Q e f o A W x) ∧ ∀ x, B x → A x
```

### [pm_missing](ReturnProdGap.lean#L67)

Theorem

```lean
theorem pm_missing {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ∃ U, mc_pos (Links K) e f o U ∧ ¬ mc_real (Links K) e f U
```

### [pm_small_gap](ReturnProdGap.lean#L79)

Theorem

```lean
theorem pm_small_gap {S : Nat → X → Prop} (j : hr_gap K L e f o S)
    (oy : NormLess (Links K) e o y) :
    ∃ V U W A B, pm_channels (Links K) e f o V U W A B ∧
      lub_upper (Links K) e f A y ∧ lub_upper (Links K) e f B y ∧
      ¬ mc_real (Links K) e f A ∧ ¬ mc_real (Links K) e f B
```

## ReturnProdSelection

### [pm_local](ReturnProdSelection.lean#L48)

Definition

```lean
def pm_local (K : X → X → X → Prop) (e : X) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (E F O y : Y),
    cx_frame K e R E F O ∧ NormLess R E O y ∧ NormLess R E y E ∧
    ∀ B, mc_pos R E F O B → lub_upper R E F B y → mc_real R E F B
```

### [pm_complete](ReturnProdSelection.lean#L53)

Theorem

```lean
theorem pm_complete (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ A, mc_pos Q e f o A → mc_real Q e f A) ↔ lub_complete Q e f
```

### [pm_frame](ReturnProdSelection.lean#L73)

Theorem

```lean
theorem pm_frame (p : rf_solution Q e K L) (u : cx_frame K e R E F O)
    (oi : NormLess R E O I) :
    (∀ B, mc_pos R E F O B → lub_upper R E F B I → mc_real R E F B) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [pm_local_iff](ReturnProdSelection.lean#L83)

Theorem

```lean
theorem pm_local_iff (p : rf_solution Q e K L) :
    pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [pm_local_closed](ReturnProdSelection.lean#L93)

Theorem

```lean
theorem pm_local_closed (p : rf_solution Q e K L) : pm_local K e ↔ rv_closed K
```

### [pm_no_local](ReturnProdSelection.lean#L96)

Theorem

```lean
theorem pm_no_local {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ¬ pm_local K e
```

### [pm_class](ReturnProdSelection.lean#L103)

Theorem

```lean
theorem pm_class (p : rf_solution Q e K L) (q : rf_solution R E C D')
    (a : pm_local K e) : pm_local C E
    ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

## ReturnProdRecord

### [pm_record](ReturnProdRecord.lean#L52)

Theorem

```lean
theorem pm_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (pm_local K e ↔ rv_closed K) ∧
      (pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        (∀ U, mc_pos R E F O U →
          ∃ V, mc_pos R E F O V ∧ ∀ y, pm_mul R E F O V V y ↔ U y) ∧
        (hr_bounded R E F →
          (∀ U, mc_pos R E F O U → (pm_live R E O U ↔
            ∃ V, mc_pos R E F O V ∧ ∀ y, pm_mul R E F O U V y ↔ mc_point R E F E y)) ∧
          (∀ V, (∃ U W A B, pm_channels R E F O V U W A B) ↔ mc_pos R E F O V ∧ V E) ∧
          (∀ A, (∃ V U W B, pm_channels R E F O V U W A B) ↔ mc_pos R E F O A) ∧
          (∀ B, (∃ V U W A, pm_channels R E F O V U W A B) ↔
            mc_pos R E F O B ∧ ∃ y, lub_upper R E F B y ∧ NormLess R E y E))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnProdSix

### [pm_six](ReturnProdSix.lean#L48)

Theorem

```lean
theorem pm_six (s : Start Q e f o)
    (cover : ∀ z, NormBelow Q e f e z → ∀ y, Cube Q e z y → U y)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (eu : NormBelow Q e f e u) (ue : Plus Q e f u e t)
    (dt : Times Q e f d t a) (na : Times Q e f n a x) : U x
```

### [pm_positive_span](ReturnProdSix.lean#L93)

Theorem

```lean
theorem pm_positive_span (s : Start Q e f o)
    (cover : ∀ z, NormBelow Q e f e z → ∀ y, Cube Q e z y → U y)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (ox : NormBelow Q e f o x) : U x
```

### [pm_diagonal_span](ReturnProdSix.lean#L129)

Theorem

```lean
theorem pm_diagonal_span (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (sub : ∀ i j k, U i → U k → Plus (Links K) e f i j k → U j)
    (side : (∀ x b, K x x b → U b) ∨
      (∀ x b, UnitInterior (Links K) x → L x x b → U b)) :
    ∀ x, Adjoint (Links K) e f x x → U x
```

## ReturnProdLine

### [pm_same_values](ReturnProdLine.lean#L48)

Theorem

```lean
theorem pm_same_values (h : rf_law (Links K) e o) (r : ReturnsAt K e f o)
    (obs : rf_observe (Links K) e K L) (d : X) :
    (∃ x, K x x d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d
```

### [pm_diagonal_line](ReturnProdLine.lean#L58)

Theorem

```lean
theorem pm_diagonal_line (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L) (x : X) :
    (Adjoint (Links K) e f x x ↔
      ∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        (∀ y b, K y y b → U b) → U x) ∧
    (Adjoint (Links K) e f x x ↔
      ∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        (∀ y b, UnitInterior (Links K) y → L y y b → U b) → U x)
```

### [pm_fold_line](ReturnProdLine.lean#L80)

Theorem

```lean
theorem pm_fold_line (p : rf_solution Q e K L) (h : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (r : ReturnsAt K e f o) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ d, (∃ x, K x x d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d) ∧
      (∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        ((∀ x b, K x x b → U b) ∨ (∀ x b, UnitInterior (Links K) x → L x x b → U b)) →
          ∀ x, Adjoint (Links K) e f x x → U x) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
