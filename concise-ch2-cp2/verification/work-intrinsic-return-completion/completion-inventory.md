# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [completion-audit.json](completion-audit.json).

## ReturnCompletionBase

### [lub_upper](ReturnCompletionBase.lean#L47)

Definition

```lean
def lub_upper (Q : X → X → Prop) (e f : X) (U : X → Prop) (b : X) :=
  Adjoint Q e f b b ∧ ∀ x, U x → NormBelow Q e f x b
```

### [lub_complete](ReturnCompletionBase.lean#L52)

Definition

```lean
def lub_complete (Q : X → X → Prop) (e f : X) :=
  ∀ U : X → Prop, (∀ x, U x → Adjoint Q e f x x) → (∃ x, U x) →
    (∃ b, lub_upper Q e f U b) →
    ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b
```

### [lub_dense](ReturnCompletionBase.lean#L58)

Definition

```lean
def lub_dense (Q : X → X → Prop) (e f o : X) :=
  ∀ {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
    (∀ z, cb_constructible Q e f o z → NormLess Q e x z → NormLess Q e z y → False) → False
```

### [lub_match](ReturnCompletionBase.lean#L64)

Definition

```lean
def lub_match (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) (x : X) (y : Y) :=
  Adjoint Q e f x x ∧ Adjoint R E F y y ∧
  ∀ {a b}, T a b → (NormLess Q e a x ↔ NormLess R E b y)
```

### [lub_le](ReturnCompletionBase.lean#L69)

Theorem

```lean
theorem lub_le (s : Start Q e f o) (p : NormLess Q e x y) : NormBelow Q e f x y
```

### [lub_lt](ReturnCompletionBase.lean#L72)

Theorem

```lean
theorem lub_lt (s : Start Q e f o) (p : NormBelow Q e f x y) (n : x ≠ y) : NormLess Q e x y
```

### [lub_total](ReturnCompletionBase.lean#L75)

Theorem

```lean
theorem lub_total (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormBelow Q e f x y ∨ NormBelow Q e f y x
```

### [lub_cases](ReturnCompletionBase.lean#L82)

Theorem

```lean
theorem lub_cases (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormLess Q e x y ∨ NormBelow Q e f y x
```

### [lub_absurd](ReturnCompletionBase.lean#L94)

Theorem

```lean
theorem lub_absurd (s : Start Q e f o) (a : NormLess Q e x y) (b : NormBelow Q e f y x) :
    False
```

## ReturnCompletionDecided

### [lub_decided](ReturnCompletionDecided.lean#L48)

Definition

```lean
def lub_decided (Q : X → X → Prop) (e f o : X) :=
  ∀ U : X → Prop, (∀ x, U x → cb_constructible Q e f o x) →
    (∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x) →
    (∃ x, U x) → (∃ b, lub_upper Q e f U b) →
    ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b
```

### [lub_decided_of](ReturnCompletionDecided.lean#L54)

Theorem

```lean
theorem lub_decided_of (s : Start Q e f o) (c : lub_complete Q e f) :
    lub_decided Q e f o
```

### [lub_decide_le](ReturnCompletionDecided.lean#L58)

Theorem

```lean
theorem lub_decide_le (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormBelow Q e f x y ∨ ¬ NormBelow Q e f x y
```

## ReturnCompletionWindow

### [lub_cap](ReturnCompletionWindow.lean#L48)

Definition

```lean
def lub_cap (Q : X → X → Prop) (e o z : X) :=
  (∃ x, Projective.quadrance Q e true o x z) ∨ (NormTest Q e e z ∧ NormTest Q e z e)
```

### [lub_window](ReturnCompletionWindow.lean#L52)

Definition

```lean
def lub_window (Q : X → X → Prop) (e o : X) :=
  ∀ U : X → Prop, (∀ z, U z → ∃ x, Projective.quadrance Q e true o x z) →
    (∃ z, U z) → ∃ a, lub_cap Q e o a ∧ (∀ z, U z → NormTest Q e z a) ∧
      ∀ b, lub_cap Q e o b → (∀ z, U z → NormTest Q e z b) → NormTest Q e a b
```

### [lub_table](ReturnCompletionWindow.lean#L58)

Definition

```lean
def lub_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lub_window (Links K) e o
```

## ReturnCompletionOrder

### [lub_flip](ReturnCompletionOrder.lean#L46)

Theorem

```lean
theorem lub_flip (xi : lub_match Q e f R E F T x I) :
    lub_match R E F Q e f (Reverse T) I x
```

### [lub_generated](ReturnCompletionOrder.lean#L50)

Theorem

```lean
theorem lub_generated (h : rf_law Q e o) (s : Start Q e f o)
    (_k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) :
    lub_match Q e f R E F T x I
```

### [lub_reflect](ReturnCompletionOrder.lean#L65)

Theorem

```lean
theorem lub_reflect (h : rf_law Q e o) (s : Start Q e f o)
    (p : lub_dense Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (sub : ∀ z, cb_constructible Q e f o z → NormLess Q e z x → NormLess Q e z y) :
    NormBelow Q e f x y
```

### [lub_unique](ReturnCompletionOrder.lean#L74)

Theorem

```lean
theorem lub_unique (k : rf_law R E O) (t : Start R E F O) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (xj : lub_match Q e f R E F T x J) : I=J
```

### [lub_compare_le](ReturnCompletionOrder.lean#L84)

Theorem

```lean
theorem lub_compare_le (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J
```

### [lub_compare](ReturnCompletionOrder.lean#L102)

Theorem

```lean
theorem lub_compare (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J) :
    NormLess Q e x y ↔ NormLess R E I J
```

## ReturnCompletionDensity

### [lub_shift_impossible](ReturnCompletionDensity.lean#L48)

Theorem

```lean
theorem lub_shift_impossible (s : Start Q e f o) (c : lub_decided Q e f o)
    (sr : SquareValue Q e f r) (nr : ¬ Origin Q r)
    (inside : ∀ x, U x → cb_constructible Q e f o x)
    (dec : ∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x)
    (pop : ∃ x, U x)
    (bound : ∃ b, lub_upper Q e f U b)
    (step : ∀ x, U x → ∃ y, U y ∧ Plus Q e f x r y) : False
```

### [lub_cofinal](ReturnCompletionDensity.lean#L70)

Theorem

```lean
theorem lub_cofinal (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ax : Adjoint Q e f x x) :
    (∀ z, cb_constructible Q e f o z → NormLess Q e x z → False) → False
```

### [lub_coinitial](ReturnCompletionDensity.lean#L87)

Theorem

```lean
theorem lub_coinitial (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ax : Adjoint Q e f x x) :
    (∀ z, cb_constructible Q e f o z → NormBelow Q e f z x → False) → False
```

### [lub_small_step](ReturnCompletionDensity.lean#L105)

Theorem

```lean
theorem lub_small_step (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d) :
    (∀ r, cb_constructible Q e f o r → SquareValue Q e f r →
      ¬ Origin Q r → NormLess Q e r d → False) → False
```

### [lub_step_below](ReturnCompletionDensity.lean#L135)

Theorem

```lean
theorem lub_step_below (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (gap : Plus Q e f x d y) (zx : NormBelow Q e f z x)
    (ar : Adjoint Q e f r r) (rd : NormLess Q e r d)
    (step : Plus Q e f z r w) : NormLess Q e w y
```

### [lub_decided_dense](ReturnCompletionDensity.lean#L152)

Theorem

```lean
theorem lub_decided_dense (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    lub_dense Q e f o
```

### [lub_density](ReturnCompletionDensity.lean#L175)

Theorem

```lean
theorem lub_density (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f) :
    lub_dense Q e f o
```

## ReturnCompletionBounded

### [lub_bounded](ReturnCompletionBounded.lean#L49)

Theorem

```lean
theorem lub_bounded (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o)
    (m : ge_match Q e f o R E F O T)
    (full : lub_decided R E F O) (ax : Adjoint Q e f x x)
    (ox : NormBelow Q e f o x) (xe : NormBelow Q e f x e) :
    ∃ I, lub_match Q e f R E F T x I
```

## ReturnCompletionInverse

### [lub_cone](ReturnCompletionInverse.lean#L46)

Theorem

```lean
theorem lub_cone (s : Start Q e f o) (l : NormBelow Q e f o x) : SquareValue Q e f x
```

### [lub_nonneg](ReturnCompletionInverse.lean#L53)

Theorem

```lean
theorem lub_nonneg (s : Start Q e f o) (sx : SquareValue Q e f x) :
    NormBelow Q e f o x
```

### [lub_live](ReturnCompletionInverse.lean#L59)

Theorem

```lean
theorem lub_live (s : Start Q e f o) (a : NormLess Q e o x) : ¬ Origin Q x
```

### [lub_pos_inv](ReturnCompletionInverse.lean#L62)

Theorem

```lean
theorem lub_pos_inv (s : Start Q e f o) (a : NormLess Q e o x)
    (b : Times Q e f x y e) : NormLess Q e o y
```

### [lub_inv_le](ReturnCompletionInverse.lean#L70)

Theorem

```lean
theorem lub_inv_le (s : Start Q e f o) (a : NormLess Q e o x) (b : NormLess Q e o y)
    (xu : Times Q e f x u e) (yv : Times Q e f y v e) :
    NormBelow Q e f x y ↔ NormBelow Q e f v u
```

### [lub_inv_lt](ReturnCompletionInverse.lean#L82)

Theorem

```lean
theorem lub_inv_lt (s : Start Q e f o) (a : NormLess Q e o x) (b : NormLess Q e o y)
    (xu : Times Q e f x u e) (yv : Times Q e f y v e) :
    NormLess Q e x y ↔ NormLess Q e v u
```

## ReturnCompletionAdd

### [lub_add_shift](ReturnCompletionAdd.lean#L47)

Theorem

```lean
theorem lub_add_shift (s : Start Q e f o)
    (l : Plus Q e f a x u) (r : Plus Q e f a y v) :
    NormLess Q e u v ↔ NormLess Q e x y
```

### [lub_add_refine](ReturnCompletionAdd.lean#L62)

Theorem

```lean
theorem lub_add_refine (s : Start Q e f o) (p : lub_dense Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (ac : Adjoint Q e f c c) (sum : Plus Q e f x y z) (lt : NormLess Q e c z)
    (deny : ∀ a b d, cb_constructible Q e f o a → cb_constructible Q e f o b →
      Plus Q e f a b d → NormLess Q e a x → NormLess Q e b y → NormLess Q e c d → False) :
    False
```

### [lub_add_below](ReturnCompletionAdd.lean#L84)

Theorem

```lean
theorem lub_add_below (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ab : Plus Q e f a b d) (sum : Plus Q e f x y z)
    (ha : NormLess Q e a x) (hb : NormLess Q e b y) : NormBelow Q e f d z
```

### [lub_add_lower](ReturnCompletionAdd.lean#L97)

Theorem

```lean
theorem lub_add_lower (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (m : ge_match Q e f o R E F O T)
    (mx : lub_match Q e f R E F T x x') (my : lub_match Q e f R E F T y y')
    (sum : Plus Q e f x y z) (sum' : Plus R E F x' y' z')
    (cc : T c c') (lt : NormLess Q e c z) : NormLess R E c' z'
```

### [lub_add_forward](ReturnCompletionAdd.lean#L118)

Theorem

```lean
theorem lub_add_forward (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (mx : lub_match Q e f R E F T x x') (my : lub_match Q e f R E F T y y')
    (mz : lub_match Q e f R E F T z z') (sum : Plus Q e f x y z) :
    Plus R E F x' y' z'
```

### [lub_add](ReturnCompletionAdd.lean#L135)

Theorem

```lean
theorem lub_add (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (lub_match Q e f R E F T) (Plus Q e f) (Plus R E F)
```

## ReturnCompletionSquare

### [lub_sq_zero](ReturnCompletionSquare.lean#L46)

Theorem

```lean
theorem lub_sq_zero (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ↔ NormBelow Q e f o x
```

### [lub_sq_shift](ReturnCompletionSquare.lean#L56)

Theorem

```lean
theorem lub_sq_shift (s : Start Q e f o)
    (l : Plus Q e f z x u) (r : Plus Q e f z y v) :
    NormLess Q e u v ↔ NormLess Q e x y
```

### [lub_sq_reverse](ReturnCompletionSquare.lean#L70)

Theorem

```lean
theorem lub_sq_reverse (s : Start Q e f o)
    (au : Plus Q e f a u o) (bv : Plus Q e f b v o) :
    NormLess Q e u v ↔ NormLess Q e b a
```

### [lub_sq_order](ReturnCompletionSquare.lean#L81)

Theorem

```lean
theorem lub_sq_order (s : Start Q e f o)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v) :
    NormLess Q e u v ↔ NormLess Q e a b
```

### [lub_sq_probe](ReturnCompletionSquare.lean#L97)

Theorem

```lean
theorem lub_sq_probe (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (xx : Times Q e f x x y)
    (ii : Times R E F I I J) (ma : T a a') :
    NormLess Q e a y ↔ NormLess R E a' J
```

### [lub_square](ReturnCompletionSquare.lean#L137)

Theorem

```lean
theorem lub_square (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J)
    (xx : Times Q e f x x y) : Times R E F I I J
```

## ReturnCompletionLift

### [lub_reciprocal](ReturnCompletionLift.lean#L49)

Theorem

```lean
theorem lub_reciprocal (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (pos : NormLess Q e o x)
    (xy : Times Q e f x y e) (ij : Times R E F I J E) :
    lub_match Q e f R E F T y J
```

### [lub_negate](ReturnCompletionLift.lean#L77)

Theorem

```lean
theorem lub_negate (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I)
    (xy : Plus Q e f x y o) (ij : Plus R E F I J O) :
    lub_match Q e f R E F T y J
```

## ReturnCompletionTotal

### [lub_unit_positive](ReturnCompletionTotal.lean#L47)

Theorem

```lean
theorem lub_unit_positive (s : Start Q e f o) : NormLess Q e o e
```

### [lub_nonnegative_image](ReturnCompletionTotal.lean#L52)

Theorem

```lean
theorem lub_nonnegative_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided R E F O) (ax : Adjoint Q e f x x) (ox : NormBelow Q e f o x) :
    ∃ I, lub_match Q e f R E F T x I
```

### [lub_image](ReturnCompletionTotal.lean#L74)

Theorem

```lean
theorem lub_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided R E F O) (x : X) (ax : Adjoint Q e f x x) :
    ∃ I, lub_match Q e f R E F T x I
```

## ReturnCompletionProduct

### [lub_product](ReturnCompletionProduct.lean#L48)

Theorem

```lean
theorem lub_product (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (cover : ∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J)
    (zh : lub_match Q e f R E F T z z') (prod : Times Q e f x y z) : Times R E F I J z'
```

### [lub_fixed](ReturnCompletionProduct.lean#L85)

Theorem

```lean
theorem lub_fixed (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (cover : ∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I)
    (onto : ∀ I, Adjoint R E F I I → ∃ x, lub_match Q e f R E F T x I) :
    cx_fixed Q e f R E F (lub_match Q e f R E F T)
```

### [lub_full](ReturnCompletionProduct.lean#L101)

Theorem

```lean
theorem lub_full (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided Q e f o) (d : lub_decided R E F O) :
    cx_fixed Q e f R E F (lub_match Q e f R E F T)
```

## ReturnCompletionRigid

### [lub_extension](ReturnCompletionRigid.lean#L48)

Theorem

```lean
theorem lub_extension (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : cx_fixed Q e f R E F W) (xi : W x I) :
    lub_match Q e f R E F T x I
```

### [lub_rigid](ReturnCompletionRigid.lean#L64)

Theorem

```lean
theorem lub_rigid (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (q : lub_dense R E F O) (m : ge_match Q e f o R E F O T)
    (n : cx_fixed Q e f R E F W) (x : X) (y : Y) :
    W x y ↔ lub_match Q e f R E F T x y
```

### [lub_cut_criterion](ReturnCompletionRigid.lean#L76)

Theorem

```lean
theorem lub_cut_criterion (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T) :
    (∃ W, cx_fixed Q e f R E F W) ↔
      (∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I) ∧
      (∀ I, Adjoint R E F I I → ∃ x, lub_match Q e f R E F T x I)
```

### [lub_canonical](ReturnCompletionRigid.lean#L96)

Theorem

```lean
theorem lub_canonical (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (c : lub_decided Q e f o) (d : lub_decided R E F O) :
    ∃ T, cx_fixed Q e f R E F T ∧
      ∀ W, cx_fixed Q e f R E F W → ∀ x y, W x y ↔ T x y
```

## ReturnCompletionRadial

### [lub_rad_bounds](ReturnCompletionRadial.lean#L48)

Theorem

```lean
theorem lub_rad_bounds (s : Start Q e f o) (h : Projective.metric Q e true o x z t) :
    Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e
```

### [lub_rad_realize](ReturnCompletionRadial.lean#L63)

Theorem

```lean
theorem lub_rad_realize (s : Start Q e f o) (sz : SquareValue Q e f z)
    (st : SquareValue Q e f t) (nt : ¬ Origin Q t) (tz : Plus Q e f t z e) :
    ∃ x, Radial Q e x ∧ Projective.metric Q e true o x z t
```

### [lub_rad_axis](ReturnCompletionRadial.lean#L81)

Theorem

```lean
theorem lub_rad_axis (s : Start Q e f o)
    (lo : NormBelow Q e f o z) (hi : NormLess Q e z e) :
    ∃ x, Radial Q e x ∧ Projective.quadrance Q e true o x z
```

### [lub_radial](ReturnCompletionRadial.lean#L96)

Theorem

```lean
theorem lub_radial (s : Start Q e f o) :
    (∃ x, Projective.quadrance Q e true o x z) ↔
      Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e
```

## ReturnCompletionRadialBatch

### [lub_rad_send](ReturnCompletionRadialBatch.lean#L48)

Theorem

```lean
theorem lub_rad_send (L : X → Y → Prop) (u : Batch U)
    (one : ∀ x, ∃ z, L x z ∧ ∀ w, L x w → w=z) :
    Batch (fun z => ∃ x, U x ∧ L x z)
```

### [lub_rad_batch](ReturnCompletionRadialBatch.lean#L69)

Theorem

```lean
theorem lub_rad_batch (s : Start Q e f o) (u : Batch U) :
    Batch (fun z => ∃ x, U x ∧ Projective.quadrance Q e true o x z)
```

### [lub_rad_image](ReturnCompletionRadialBatch.lean#L78)

Theorem

```lean
theorem lub_rad_image (d : Bridge Q R T) (m : ir_carry T K C) (a : T o O)
    (u : Batch U) (one : ∀ x, ∃ z, C O x z ∧ ∀ w, C O x w → w=z) :
    Batch (fun z => ∃ x y, U x ∧ T x y ∧ C O y z)
```

## ReturnCompletionInterval

### [lub_interval](ReturnCompletionInterval.lean#L48)

Definition

```lean
def lub_interval (Q : X → X → Prop) (e f o : X) :=
  ∀ U : X → Prop, (∀ x, U x → Adjoint Q e f x x ∧ NormBelow Q e f o x ∧ NormLess Q e x e) →
    (∃ x, U x) → ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b
```

### [lub_int_coord](ReturnCompletionInterval.lean#L53)

Definition

```lean
def lub_int_coord (Q : X → X → Prop) (e f a d x y : X) :=
  ∃ w, Times Q e f d y w ∧ Plus Q e f a w x
```

### [lub_int_compare](ReturnCompletionInterval.lean#L56)

Theorem

```lean
theorem lub_int_compare (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (i : lub_int_coord Q e f a d x u) (j : lub_int_coord Q e f a d y v) :
    NormBelow Q e f x y ↔ NormBelow Q e f u v
```

### [lub_int_normalize](ReturnCompletionInterval.lean#L64)

Theorem

```lean
theorem lub_int_normalize (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d) (ax : Adjoint Q e f x x) :
    ∃ y, Adjoint Q e f y y ∧ lub_int_coord Q e f a d x y
```

### [lub_int_restore](ReturnCompletionInterval.lean#L74)

Theorem

```lean
theorem lub_int_restore (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (sd : SquareValue Q e f d) (ay : Adjoint Q e f y y) :
    ∃ x, Adjoint Q e f x x ∧ lub_int_coord Q e f a d x y
```

### [lub_int_window](ReturnCompletionInterval.lean#L86)

Theorem

```lean
theorem lub_int_window (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (ab : Adjoint Q e f b b) (le : NormBelow Q e f a b) :
    ∃ d z, SquareValue Q e f d ∧ ¬ Origin Q d ∧ NormLess Q e b z ∧
      lub_int_coord Q e f a d a o ∧ lub_int_coord Q e f a d z e
```

### [lub_int_bounds](ReturnCompletionInterval.lean#L108)

Theorem

```lean
theorem lub_int_bounds (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (bz : NormLess Q e b z)
    (ao : lub_int_coord Q e f a d a o) (ze : lub_int_coord Q e f a d z e)
    (xy : lub_int_coord Q e f a d x y) (ax : NormBelow Q e f a x)
    (xb : NormBelow Q e f x b) : NormBelow Q e f o y ∧ NormLess Q e y e
```

### [lub_int_complete](ReturnCompletionInterval.lean#L124)

Theorem

```lean
theorem lub_int_complete (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_interval Q e f o) : lub_complete Q e f
```

### [lub_interval_iff](ReturnCompletionInterval.lean#L153)

Theorem

```lean
theorem lub_interval_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ lub_interval Q e f o
```

## ReturnCompletionBridge

### [lub_bridge_norm](ReturnCompletionBridge.lean#L48)

Theorem

```lean
theorem lub_bridge_norm (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (i : T x x') (j : T y y') :
    NormTest Q e x y ↔ NormTest R E x' y'
```

### [lub_bridge_read](ReturnCompletionBridge.lean#L54)

Theorem

```lean
theorem lub_bridge_read (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (i : T x x') :
    (∃ u, Projective.quadrance Q e true o u x) ↔
    (∃ v, Projective.quadrance R E true O v x')
```

### [lub_bridge_cap](ReturnCompletionBridge.lean#L60)

Theorem

```lean
theorem lub_bridge_cap (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (i : T x x') :
    lub_cap Q e o x ↔ lub_cap R E O x'
```

### [lub_window_forward](ReturnCompletionBridge.lean#L69)

Theorem

```lean
theorem lub_window_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O)
    (h : lub_window Q e o) : lub_window R E O
```

### [lub_window_bridge](ReturnCompletionBridge.lean#L92)

Theorem

```lean
theorem lub_window_bridge (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) :
    lub_window Q e o ↔ lub_window R E O
```

## ReturnCompletionCap

### [lub_cap_iff](ReturnCompletionCap.lean#L51)

Theorem

```lean
theorem lub_cap_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_cap Q e o z ↔ Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormBelow Q e f z e
```

### [lub_cap_interval](ReturnCompletionCap.lean#L70)

Theorem

```lean
theorem lub_cap_interval (h : rf_law Q e o) (s : Start Q e f o) :
    lub_window Q e o ↔ lub_interval Q e f o
```

### [lub_window_iff](ReturnCompletionCap.lean#L94)

Theorem

```lean
theorem lub_window_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_window Q e o ↔ lub_complete Q e f
```

## ReturnCompletionTable

### [lub_carry](ReturnCompletionTable.lean#L49)

Theorem

```lean
theorem lub_carry (a : DistinctAxis (Links K) e) (b : DistinctAxis (Links C) E)
    (d : Bridge (Links K) (Links C) T) (g : T e E) :
    lub_table K e ↔ lub_table C E
```

### [lub_frame](ReturnCompletionTable.lean#L60)

Theorem

```lean
theorem lub_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    lub_table K e ↔ lub_complete R E F
```

### [lub_invariant](ReturnCompletionTable.lean#L75)

Theorem

```lean
theorem lub_invariant (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (b : ∃ G, Bridge (Links K) (Links C) G) : lub_table K e ↔ lub_table C E
```

## ReturnCompletionSelection

### [lub_selection](ReturnCompletionSelection.lean#L50)

Theorem

```lean
theorem lub_selection (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_table K e) :
    lub_table C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

### [lub_criterion](ReturnCompletionSelection.lean#L70)

Theorem

```lean
theorem lub_criterion {Z Z' : Type} {P : Z → Z → Prop} {P' : Z' → Z' → Prop}
    {i j m : Z} {i' j' m' : Z'} {G : Z → Z' → Prop}
    (h : rf_solution Q e K L) (k : rf_solution R E C D')
    (u : cx_frame K e P i j m) (v : cx_frame C E P' i' j' m')
    (p : lub_dense P i j m) (q : lub_dense P' i' j' m')
    (a : ge_match P i j m P' i' j' m' G) :
    (∃ T, (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ir_carry T K C ∧ ir_carry T L D') ↔
    ((∀ x, Adjoint P i j x x → ∃ y, lub_match P i j P' i' j' G x y) ∧
     (∀ y, Adjoint P' i' j' y y → ∃ x, lub_match P i j P' i' j' G x y))
```

## ReturnCompletionAvoid

### [lub_avoid](ReturnCompletionAvoid.lean#L48)

Definition

```lean
def lub_avoid (Q : X → X → Prop) (e f o : X) (U : X → Prop) (x y u v : X) :=
  ∃ z d k l w, (z=y ∨ U z) ∧ NormLess Q e x z ∧
    (∀ a, (a=y ∨ U a) → NormLess Q e x a → NormBelow Q e f z a) ∧
    Plus Q e f x d z ∧ Plus Q e f e e k ∧ Plus Q e f k e l ∧
    Times Q e f w l d ∧ NormLess Q e o w ∧ Plus Q e f x w u ∧ Plus Q e f u w v
```

### [lub_avoid_first](ReturnCompletionAvoid.lean#L54)

Theorem

```lean
theorem lub_avoid_first (h : rf_law Q e o) (s : Start Q e f o)
    (batch : Batch U) (fixed : ∀ z, U z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ z, (z=y ∨ U z) ∧ NormLess Q e x z ∧
      ∀ a, (a=y ∨ U a) → NormLess Q e x a → NormBelow Q e f z a
```

### [lub_avoid_step](ReturnCompletionAvoid.lean#L98)

Theorem

```lean
theorem lub_avoid_step (h : rf_law Q e o) (s : Start Q e f o)
    (batch : Batch U) (fixed : ∀ z, U z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ u v, lub_avoid Q e f o U x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧
      NormLess Q e u v ∧ NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
      (∀ z, U z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
      ∀ r t, lub_avoid Q e f o U x y r t → r=u ∧ t=v
```

## ReturnCompletionNest

### [lub_nest_half](ReturnCompletionNest.lean#L47)

Theorem

```lean
theorem lub_nest_half (s : Start Q e f o) :
    ∃ a, Adjoint Q e f a a ∧ NormLess Q e o a ∧ NormLess Q e a e
```

### [lub_nest_cut](ReturnCompletionNest.lean#L67)

Theorem

```lean
theorem lub_nest_cut (s : Start Q e f o)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ U, U x ∧ lub_upper Q e f U y ∧
      (∀ a, U a → Adjoint Q e f a a ∧ NormBelow Q e f x a) ∧
      ∀ n, ∃ u v, U u ∧ lub_upper Q e f U v ∧
        ∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False
```

### [lub_nest_exclude](ReturnCompletionNest.lean#L132)

Theorem

```lean
theorem lub_nest_exclude {S : Nat → X → Prop}
    (avoid : ∀ n, ∃ u v, U u ∧ lub_upper Q e f U v ∧
      ∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False)
    (bound : lub_upper Q e f U z) (least : ∀ b, lub_upper Q e f U b → NormBelow Q e f z b) :
    ∀ n, ¬ S n z
```

### [lub_nest_band](ReturnCompletionNest.lean#L141)

Theorem

```lean
theorem lub_nest_band (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ z, Adjoint Q e f z z ∧ NormBelow Q e f x z ∧ NormBelow Q e f z y ∧
      ∀ n, ¬ S n z
```

### [lub_nest](ReturnCompletionNest.lean#L155)

Theorem

```lean
theorem lub_nest (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v) :
    ∃ z, Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e ∧ ∀ n, ¬ S n z
```

## ReturnCompletionSchedule

### [lub_schedule](ReturnCompletionSchedule.lean#L50)

Theorem

```lean
theorem lub_schedule (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n))
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) :
    ∃ z, (∃ x, Projective.quadrance Q e true o x z) ∧ ∀ n, ¬ S n z
```

### [lub_missed](ReturnCompletionSchedule.lean#L60)

Theorem

```lean
theorem lub_missed (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n)) :
    ∃ z, (∃ x, Projective.quadrance Q e true o x z) ∧
      ∀ n x, S n x → ¬ Projective.quadrance Q e true o x z
```

### [lub_bridge_missed](ReturnCompletionSchedule.lean#L73)

Theorem

```lean
theorem lub_bridge_missed (h : rf_law R E O) (s : Start R E F O) (c : lub_complete R E F)
    (d : Bridge Q R T) (a : T o O) (m : ir_carry T K (Projective.quadrance R E true))
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n)) :
    ∃ z, (∃ x, K o x z) ∧ ∀ n x, S n x → ¬ K o x z
```

## ReturnCompletionGap

### [lub_gap](ReturnCompletionGap.lean#L50)

Theorem

```lean
theorem lub_gap (h : rf_law Q e o) (s : Start Q e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) (all : ∀ x, ∃ n, S n x) :
    ∃ U, U o ∧ (∀ z, U z → ∃ x, Projective.quadrance Q e true o x z) ∧
      ¬ ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b
```

### [lub_escape](ReturnCompletionGap.lean#L75)

Theorem

```lean
theorem lub_escape (h : rf_solution Q e K L) (c : lub_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ o x z, Origin (Links K) o ∧ ReadQ K o x z ∧ ReadQ L o x z ∧
      ∀ n y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z
```

### [lub_uncovered](ReturnCompletionGap.lean#L87)

Theorem

```lean
theorem lub_uncovered (h : rf_solution Q e K L) (c : lub_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ x, ∀ n, ¬ S n x
```

## ReturnCompletionGrowth

### [lub_extend](ReturnCompletionGrowth.lean#L48)

Theorem

```lean
theorem lub_extend (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (small : Batch U) (live : ∃ x, U x) {V : X → Prop} (request : Batch V) :
    ∃ W, cl_larger K U W ∧ nx_stage K (Dual (Links K) e false) U W ∧
      ro_keep (Links K) U W ∧ ∀ x, V x → W x
```

### [lub_fresh](ReturnCompletionGrowth.lean#L64)

Theorem

```lean
theorem lub_fresh (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (c : lub_table K e) (small : Batch U) (live : ∃ x, U x)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ W x z, cl_larger K U W ∧ nx_stage K (Dual (Links K) e false) U W ∧
      ro_keep (Links K) U W ∧ W o ∧ W x ∧ W z ∧ ReadQ K o x z ∧
      ∀ n y, S n y → ¬ ReadQ K o y z
```

## ReturnCompletionHistory

### [lub_coverage](ReturnCompletionHistory.lean#L48)

Theorem

```lean
theorem lub_coverage (j : cu_history K L e f o S) :
    (∀ n, Batch (S n)) ∧ ∀ x, ∃ n, S n x
```

### [lub_history](ReturnCompletionHistory.lean#L58)

Theorem

```lean
theorem lub_history (j : cu_history K L e f o S) :
    ¬ lub_table K e ∧
    ∃ U, U o ∧ (∀ z, U z → ∃ x, ReadQ K o x z ∧ ReadQ L o x z) ∧
      ¬ ∃ a, lub_upper (Links K) e f U a ∧
        ∀ b, lub_upper (Links K) e f U b → NormBelow (Links K) e f a b
```

### [lub_examples](ReturnCompletionHistory.lean#L79)

Theorem

```lean
theorem lub_examples :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧ ¬ lub_table K e ∧ ¬ lub_table C E
```

### [lub_not_forced](ReturnCompletionHistory.lean#L88)

Theorem

```lean
theorem lub_not_forced :
    ¬ (∀ (X : Type) (Q : X → X → Prop) (e : X) K L,
      rf_solution Q e K L → lub_table K e)
```

## ReturnCompletionLogic

### [lub_binary](ReturnCompletionLogic.lean#L49)

Definition

```lean
def lub_binary (o a : X) (P : Prop) (x : X) := x=o ∨ (x=a ∧ P)
```

### [lub_binary_bound](ReturnCompletionLogic.lean#L51)

Theorem

```lean
theorem lub_binary_bound (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ox : NormLess Q e o x) (P : Prop) : lub_upper Q e f (lub_binary o x P) x
```

### [lub_binary_iff](ReturnCompletionLogic.lean#L60)

Theorem

```lean
theorem lub_binary_iff (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ox : NormLess Q e o x) (P : Prop) :
    (∃ a, lub_upper Q e f (lub_binary o x P) a ∧
      ∀ b, lub_upper Q e f (lub_binary o x P) b → NormBelow Q e f a b) ↔
    (¬ P ∨ ¬ ¬ P)
```

### [lub_max_iff](ReturnCompletionLogic.lean#L86)

Theorem

```lean
theorem lub_max_iff (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ox : NormLess Q e o x) (P : Prop) :
    (∃ a, lub_binary o x P a ∧ lub_upper Q e f (lub_binary o x P) a) ↔ P ∨ ¬ P
```

### [lub_weak_em](ReturnCompletionLogic.lean#L100)

Theorem

```lean
theorem lub_weak_em (h : rf_solution Q e K L) (c : lub_table K e) (P : Prop) :
    ¬ P ∨ ¬ ¬ P
```

## ReturnCompletionSplit

### [lub_split_cut](ReturnCompletionSplit.lean#L51)

Definition

```lean
def lub_split_cut (Q : X → X → Prop) (e f o : X) (U : X → Prop) (a : X) : Prop :=
  cb_constructible Q e f o a ∧ ¬ ¬ ∃ x, U x ∧ NormBelow Q e f a x
```

### [lub_split_decide](ReturnCompletionSplit.lean#L56)

Theorem

```lean
theorem lub_split_decide (em : ∀ P : Prop, ¬ P ∨ ¬ ¬ P)
    (ca : cb_constructible Q e f o a) :
    lub_split_cut Q e f o U a ∨ ¬ lub_split_cut Q e f o U a
```

### [lub_split_upper](ReturnCompletionSplit.lean#L66)

Theorem

```lean
theorem lub_split_upper (h : rf_law Q e o) (s : Start Q e f o)
    (p : lub_dense Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x) (b : X) :
    lub_upper Q e f U b ↔ lub_upper Q e f (lub_split_cut Q e f o U) b
```

### [lub_split_interval](ReturnCompletionSplit.lean#L90)

Theorem

```lean
theorem lub_split_interval (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (em : ∀ P : Prop, ¬ P ∨ ¬ ¬ P) :
    lub_interval Q e f o
```

### [lub_split_binary](ReturnCompletionSplit.lean#L105)

Theorem

```lean
theorem lub_split_binary (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_complete Q e f) (P : Prop) : ¬ P ∨ ¬ ¬ P
```

### [lub_split](ReturnCompletionSplit.lean#L116)

Theorem

```lean
theorem lub_split (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ lub_decided Q e f o ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnCompletionPreserve

### [lub_test](ReturnCompletionPreserve.lean#L49)

Definition

```lean
def lub_test (K : X → X → X → Prop) (e : X) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y),
    cx_frame K e R E F O ∧ lub_decided R E F O
```

### [lub_preserve](ReturnCompletionPreserve.lean#L53)

Theorem

```lean
theorem lub_preserve (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (c : lub_decided Q e f o) :
    lub_decided R E F O
```

### [lub_test_frame](ReturnCompletionPreserve.lean#L88)

Theorem

```lean
theorem lub_test_frame (u : cx_frame K e R E F O) :
    lub_test K e ↔ lub_decided R E F O
```

## ReturnCompletionClass

### [lub_class](ReturnCompletionClass.lean#L50)

Theorem

```lean
theorem lub_class (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_test K e) :
    lub_test C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

### [lub_logic_split](ReturnCompletionClass.lean#L71)

Theorem

```lean
theorem lub_logic_split (h : rf_solution Q e K L) :
    lub_table K e ↔ lub_test K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [lub_one](ReturnCompletionClass.lean#L79)

Theorem

```lean
theorem lub_one (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_test K e) :
    lub_test C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G K C
```

## ReturnCompletionDecGap

### [lub_dec_separate](ReturnCompletionDecGap.lean#L51)

Theorem

```lean
theorem lub_dec_separate (h : rf_law Q e o) (s : Start Q e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n))
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ U, U x ∧ lub_upper Q e f U y ∧ (∀ a, U a → Adjoint Q e f a a) ∧
      ∀ n z, S n z → (∃ a, U a ∧ NormLess Q e z a) ∨
        ∃ b, lub_upper Q e f U b ∧ NormLess Q e b z
```

### [lub_dec_gap](ReturnCompletionDecGap.lean#L71)

Theorem

```lean
theorem lub_dec_gap (h : rf_law Q e o) (s : Start Q e f o) (p : lub_dense Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z)
    (all : ∀ x z, Projective.quadrance Q e true o x z → ∃ n, B n z) :
    ∃ W, W o ∧ (∀ z, W z → cb_constructible Q e f o z ∧
        ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ z, cb_constructible Q e f o z → W z ∨ ¬ W z) ∧
      (∃ b, lub_upper Q e f W b) ∧
      ¬ ∃ z, lub_upper Q e f W z ∧ ∀ b, lub_upper Q e f W b → NormBelow Q e f z b
```

### [lub_dec_missed](ReturnCompletionDecGap.lean#L126)

Theorem

```lean
theorem lub_dec_missed (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z)
    (all : ∀ x z, Projective.quadrance Q e true o x z → ∃ n, B n z) : False
```

### [lub_dec_uncovered](ReturnCompletionDecGap.lean#L134)

Theorem

```lean
theorem lub_dec_uncovered (h : rf_solution Q e K L) (c : lub_test K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) : ¬ ∀ x, ∃ n, S n x
```

## ReturnCompletionRecord

### [lub_history_decided](ReturnCompletionRecord.lean#L49)

Theorem

```lean
theorem lub_history_decided {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ¬ lub_test K e
```

### [lub_counter](ReturnCompletionRecord.lean#L55)

Theorem

```lean
theorem lub_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧ ¬ lub_test K e ∧ ¬ lub_test C E
```

### [lub_record](ReturnCompletionRecord.lean#L65)

Theorem

```lean
theorem lub_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (lub_table K e ↔ lub_test K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D → lub_test K e →
         (lub_test C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
            (∀ y, ∃ x, G x y) ∧ ir_carry G K C)) ∧
       (∀ S : Nat → X → Prop, (∀ n, Batch (S n)) → lub_test K e → ¬ ∀ x, ∃ n, S n x) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
