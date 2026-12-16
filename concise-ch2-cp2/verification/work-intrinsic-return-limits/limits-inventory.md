# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [limits-audit.json](limits-audit.json).

## ReturnLimitBase

### [lim_listing](ReturnLimitBase.lean#L47)

Definition

```lean
def lim_listing (Q : X → X → Prop) (e f o : X) (D : Nat → X → Prop) :=
  (∀ n, ∃ z, D n z ∧ ∀ w, D n w → w=z) ∧
  (∀ n z, D n z → cb_constructible Q e f o z) ∧
  ∀ z, cb_constructible Q e f o z → ∃ n, D n z
```

### [lim_wlpo](ReturnLimitBase.lean#L53)

Definition

```lean
def lim_wlpo : Prop :=
  ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) → (∀ n, ¬ P n) ∨ ¬ (∀ n, ¬ P n)
```

### [lim_sequence](ReturnLimitBase.lean#L57)

Definition

```lean
def lim_sequence (S : Nat → X → Prop) :=
  ∀ n, ∃ z, S n z ∧ ∀ w, S n w → w=z
```

### [lim_rise](ReturnLimitBase.lean#L61)

Definition

```lean
def lim_rise (Q : X → X → Prop) (e f o : X) :=
  ∀ S : Nat → X → Prop, lim_sequence S →
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w) →
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

## ReturnLimitListing

### [lim_codes](ReturnLimitListing.lean#L50)

Theorem

```lean
theorem lim_codes (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ D, lim_listing Q e f o D
```

## ReturnLimitLogic

### [lim_logic_search](ReturnLimitLogic.lean#L48)

Theorem

```lean
theorem lim_logic_search (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) (k : Nat) :
    (∀ n, n < k → ¬ P n) ∨ ∃ n, n < k ∧ P n ∧ ∀ i, P i → n ≤ i
```

### [lim_logic_test](ReturnLimitLogic.lean#L66)

Theorem

```lean
theorem lim_logic_test (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D)
    (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) (cz : cb_constructible Q e f o z) :
    (∀ m, D m z → ∃ i, i ≤ m ∧ P i) ∨ ¬ (∀ m, D m z → ∃ i, i ≤ m ∧ P i)
```

### [lim_logic_floor](ReturnLimitLogic.lean#L89)

Theorem

```lean
theorem lim_logic_floor (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) (n : Nat) :
    ∃ b, Adjoint Q e f b b ∧ NormLess Q e o b ∧ NormBelow Q e f b e ∧
      ∀ m, m < n → ∀ z, D m z → NormLess Q e o z → NormBelow Q e f b z
```

### [lim_logic](ReturnLimitLogic.lean#L122)

Theorem

```lean
theorem lim_logic (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) : lim_wlpo
```

## ReturnLimitBounds

### [lim_bounds_decide](ReturnLimitBounds.lean#L48)

Theorem

```lean
theorem lim_bounds_decide (h : rf_law Q e o) (s : Start Q e f o) (p : lim_wlpo)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) (ca : cb_constructible Q e f o a) :
    lub_split_cut Q e f o (fun z => ∃ n, S n z) a ∨
      ¬ lub_split_cut Q e f o (fun z => ∃ n, S n z) a
```

### [lim_bounds_zero](ReturnLimitBounds.lean#L66)

Theorem

```lean
theorem lim_bounds_zero (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (p : lim_wlpo) (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) (start : S 0 o)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

### [lim_bounds](ReturnLimitBounds.lean#L84)

Theorem

```lean
theorem lim_bounds (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (p : lim_wlpo) (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

## ReturnLimitRecover

### [lim_peak](ReturnLimitRecover.lean#L50)

Definition

```lean
def lim_peak (Q : X → X → Prop) (e f : X) (S : Nat → X → Prop) (n : Nat) (x : X) :=
  (∃ i, i ≤ n ∧ S i x) ∧ ∀ j y, j ≤ n → S j y → NormBelow Q e f y x
```

### [lim_peak_monotone](ReturnLimitRecover.lean#L53)

Theorem

```lean
theorem lim_peak_monotone (le : i₀ ≤ j₀)
    (p : lim_peak Q e f S i₀ x) (q : lim_peak Q e f S j₀ y) : NormBelow Q e f x y
```

### [lim_peak_fixed](ReturnLimitRecover.lean#L58)

Theorem

```lean
theorem lim_peak_fixed (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (p : lim_peak Q e f S i₀ x) : Adjoint Q e f x x
```

### [lim_peak_exists](ReturnLimitRecover.lean#L63)

Theorem

```lean
theorem lim_peak_exists (h : rf_law Q e o) (s : Start Q e f o)
    (seq : lim_sequence S) (fixed : ∀ n z, S n z → Adjoint Q e f z z) (n : Nat) :
    ∃ x, lim_peak Q e f S n x
```

### [lim_recover](ReturnLimitRecover.lean#L96)

Theorem

```lean
theorem lim_recover (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

### [lim_filter_listing](ReturnLimitRecover.lean#L145)

Theorem

```lean
theorem lim_filter_listing {D : Nat → X → Prop} (d : lim_listing Q e f o D)
    (inside : ∀ x, U x → cb_constructible Q e f o x)
    (test : ∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x) (pop : ∃ x, U x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧ ∀ x, (∃ n, S n x) ↔ U x
```

### [lim_from_rise](ReturnLimitRecover.lean#L172)

Theorem

```lean
theorem lim_from_rise (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) (r : lim_rise Q e f o) :
    lub_decided Q e f o
```

## ReturnLimitScale

### [lim_strict](ReturnLimitScale.lean#L50)

Definition

```lean
def lim_strict (Q : X → X → Prop) (e f o : X) :=
  ∀ S : Nat → X → Prop, lim_sequence S →
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) →
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

### [lim_scale_mono](ReturnLimitScale.lean#L57)

Theorem

```lean
theorem lim_scale_mono (s : Start Q e f o) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (step : ∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w)
    (le : i₀ ≤ j₀) (ix : S i₀ x) (jy : S j₀ y) : NormBelow Q e f x y
```

### [lim_scale_lt](ReturnLimitScale.lean#L71)

Theorem

```lean
theorem lim_scale_lt (s : Start Q e f o)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d)
    (xu : lub_int_coord Q e f a d x u) (yv : lub_int_coord Q e f a d y v)
    (lt : NormLess Q e x y) : NormLess Q e u v
```

### [lim_scale](ReturnLimitScale.lean#L86)

Theorem

```lean
theorem lim_scale (s : Start Q e f o) (r : lim_strict Q e f o)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (step : ∀ n z w, S n z → S (n+1) w → NormLess Q e z w)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b
```

## ReturnLimitSum

### [lim_plus](ReturnLimitSum.lean#L48)

Theorem

```lean
theorem lim_plus (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (fv : Adjoint Q e f v v) (a : Plus Q e f x y z) (b : Plus Q e f u v w)
    (xu : NormBelow Q e f x u) :
    (NormBelow Q e f y v → NormBelow Q e f z w) ∧ (NormLess Q e y v → NormLess Q e z w)
```

### [lim_subtract](ReturnLimitSum.lean#L61)

Theorem

```lean
theorem lim_subtract (s : Start Q e f o)
    (i : lim_sequence S) (j : lim_sequence A)
    (fi : ∀ n z, S n z → Adjoint Q e f z z)
    (fj : ∀ n z, A n z → Adjoint Q e f z z)
    (si : ∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w)
    (sj : ∀ n z w, A n z → A (n+1) w → NormBelow Q e f z w)
    (ua : lub_upper Q e f (fun z => ∃ n, A n z) a)
    (la : ∀ b, lub_upper Q e f (fun z => ∃ n, A n z) b → NormBelow Q e f a b)
    (ur : lub_upper Q e f (fun z => ∃ n x y, S n x ∧ A n y ∧ Plus Q e f x y z) r)
    (lr : ∀ b, lub_upper Q e f (fun z => ∃ n x y, S n x ∧ A n y ∧ Plus Q e f x y z) b →
      NormBelow Q e f r b) :
    ∃ c, lub_upper Q e f (fun z => ∃ n, S n z) c ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f c b
```

## ReturnLimitAvoid

### [lim_avoid_strict](ReturnLimitAvoid.lean#L48)

Theorem

```lean
theorem lim_avoid_strict (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (step : lub_avoid Q e f o U x y u v) : NormLess Q e x u
```

### [lim_avoid](ReturnLimitAvoid.lean#L58)

Theorem

```lean
theorem lim_avoid (h : rf_law Q e o) (s : Start Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ n z, B n z → (∃ u, S (n+1) u ∧ NormLess Q e z u) ∨
        ∃ v, lub_upper Q e f (fun z => ∃ n, S n z) v ∧ NormLess Q e v z) ∧
      ∀ a, lub_upper Q e f (fun z => ∃ n, S n z) a →
        (∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b) →
        (∃ x, Projective.quadrance Q e true o x a) ∧ ∀ n, ¬ B n a
```

## ReturnLimitStrict

### [lim_weaken](ReturnLimitStrict.lean#L53)

Theorem

```lean
theorem lim_weaken (h : rf_law Q e o) (s : Start Q e f o)
    (r : lim_strict Q e f o) : lim_rise Q e f o
```

### [lim_decided_logic](ReturnLimitStrict.lean#L90)

Theorem

```lean
theorem lim_decided_logic (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    lim_wlpo
```

### [lim_equivalence](ReturnLimitStrict.lean#L95)

Theorem

```lean
theorem lim_equivalence (h : rf_law Q e o) (s : Start Q e f o) :
    lim_strict Q e f o ↔ lub_decided Q e f o
```

### [lim_rise_iff](ReturnLimitStrict.lean#L108)

Theorem

```lean
theorem lim_rise_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lim_rise Q e f o ↔ lim_strict Q e f o
```

## ReturnLimitProfiles

### [lim_profile](ReturnLimitProfiles.lean#L50)

Definition

```lean
def lim_profile (Q : X → X → Prop) (e o : X) :=
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest Q e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest Q e z w) →
    ∃ a, lub_cap Q e o a ∧ ∀ b, lub_cap Q e o b →
      (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)
```

### [lim_table](ReturnLimitProfiles.lean#L59)

Definition

```lean
def lim_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lim_profile (Links K) e o
```

### [lim_forward](ReturnLimitProfiles.lean#L64)

Theorem

```lean
theorem lim_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O)
    (h : lim_profile Q e o) : lim_profile R E O
```

## ReturnLimitReturn

### [lim_reproduce](ReturnLimitReturn.lean#L49)

Theorem

```lean
theorem lim_reproduce (h : rf_law Q e o) (s : Start Q e f o) (r : lim_strict Q e f o) :
    lim_profile Q e o
```

### [lim_prefix](ReturnLimitReturn.lean#L91)

Theorem

```lean
theorem lim_prefix (s : Start Q e f o) (S : Nat → X → Prop)
    (seq : lim_sequence S) (read : ∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z)
    (step : ∀ n z w, S n z → S (n+1) w → NormLess Q e z w) :
    ∃ A : Nat → X → Prop,
      (∀ n z, A n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n, ∃ z, A n z ∧ ∀ w, A n w → NormTest Q e w z) ∧
      (∀ n z, A n z → A (n+1) z) ∧
      (∀ n, ∃ z, A (n+1) z ∧ ∀ w, A n w → ¬ NormTest Q e z w) ∧
      ∀ b, (∀ n z, A n z → NormTest Q e z b) ↔ (∀ n z, S n z → NormTest Q e z b)
```

### [lim_profile_iff](ReturnLimitReturn.lean#L130)

Theorem

```lean
theorem lim_profile_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lim_profile Q e o ↔ lim_strict Q e f o
```

## ReturnLimitCubeOrder

### [lim_cube_mono](ReturnLimitCubeOrder.lean#L47)

Theorem

```lean
theorem lim_cube_mono (s : Start Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (yy : Times Q e f y y u) (uy : Times Q e f u y v) (xy : NormBelow Q e f x y) :
    NormBelow Q e f b v
```

### [lim_cube_unit](ReturnLimitCubeOrder.lean#L60)

Theorem

```lean
theorem lim_cube_unit (s : Start Q e f o) (sx : SquareValue Q e f x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) :
    (NormBelow Q e f x e → NormBelow Q e f b x) ∧
    (NormBelow Q e f e x → NormBelow Q e f x b)
```

### [lim_cube_step](ReturnLimitCubeOrder.lean#L78)

Theorem

```lean
theorem lim_cube_step (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormLess Q e o x) (ot : NormLess Q e o t)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) :
    ∃ w v z, SquareValue Q e f w ∧ Times Q e f w w v ∧ Times Q e f v w z ∧
      (NormBelow Q e f b t ↔ NormBelow Q e f x w) ∧
      (NormBelow Q e f t b ↔ NormBelow Q e f w x) ∧
      (NormBelow Q e f b t ↔ NormBelow Q e f z t)
```

## ReturnLimitCube

### [lim_cube_cut](ReturnLimitCube.lean#L49)

Theorem

```lean
theorem lim_cube_cut (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (st : SquareValue Q e f t) :
    ∃ x, Adjoint Q e f x x ∧
      ∀ w v z, SquareValue Q e f w → Times Q e f w w v → Times Q e f v w z →
        (NormBelow Q e f z t → NormBelow Q e f w x) ∧
        (¬ NormBelow Q e f z t → NormBelow Q e f x w)
```

### [lim_cube_positive](ReturnLimitCube.lean#L116)

Theorem

```lean
theorem lim_cube_positive (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ot : NormLess Q e o t) :
    ∃ x a, NormLess Q e o x ∧ Times Q e f x x a ∧ Times Q e f a x t
```

### [lim_cube_nonneg](ReturnLimitCube.lean#L142)

Theorem

```lean
theorem lim_cube_nonneg (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (st : SquareValue Q e f t) :
    ∃ x a, SquareValue Q e f x ∧ Times Q e f x x a ∧ Times Q e f a x t
```

### [lim_cube_root](ReturnLimitCube.lean#L154)

Theorem

```lean
theorem lim_cube_root (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ft : Adjoint Q e f t t) :
    ∃ x a, Adjoint Q e f x x ∧ Times Q e f x x a ∧ Times Q e f a x t
```

### [lim_cube](ReturnLimitCube.lean#L169)

Theorem

```lean
theorem lim_cube (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    cb_cube Q e f
```

## ReturnLimitColumn

### [lim_reciprocal](ReturnLimitColumn.lean#L47)

Theorem

```lean
theorem lim_reciprocal (h : rf_law Q e o) (s : Start Q e f o)
    (ft : Adjoint Q e f t t) :
    ∃ u, Adjoint Q e f u u ∧ ((Origin Q u ∧ Origin Q t) ∨ Projective.inverse Q e u t)
```

### [lim_columns](ReturnLimitColumn.lean#L65)

Theorem

```lean
theorem lim_columns (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ft : Adjoint Q e f t t) :
    (∃ x, Adjoint Q e f x x ∧ Dual Q e true x e t) ∧
    (∃ y, Adjoint Q e f y y ∧ Dual Q e false y e t)
```

## ReturnLimitTable

### [lim_frame](ReturnLimitTable.lean#L49)

Theorem

```lean
theorem lim_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    lim_table K e ↔ lim_strict R E F O
```

### [lim_table_iff](ReturnLimitTable.lean#L63)

Theorem

```lean
theorem lim_table_iff (h : rf_solution Q e K L) :
    lim_table K e ↔ lub_test K e
```

### [lim_necessary](ReturnLimitTable.lean#L68)

Theorem

```lean
theorem lim_necessary (h : rf_solution Q e K L) (a : lim_table K e) :
    lim_wlpo ∧ cb_target K e
```

### [lim_class](ReturnLimitTable.lean#L74)

Theorem

```lean
theorem lim_class (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lim_table K e) :
    lim_table C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

### [lim_labels](ReturnLimitTable.lean#L83)

Theorem

```lean
theorem lim_labels (h : rf_solution Q e K L) (a : lim_table K e)
    (z : Origin (Links K) o) (b : lub_cap (Links K) e o t) :
    (∃ x, K x e t) ∧ (∃ y, L y e t)
```

## ReturnLimitSize

### [lim_size](ReturnLimitSize.lean#L48)

Definition

```lean
def lim_size (R : Y → Y → Prop) (E F : Y) (T : X → Y → Prop) (x : X) (z : Y) :=
  ∃ y d, T x y ∧ Projective.pairing R E y y d ∧ SquareValue R E F z ∧ Times R E F z z d
```

### [lim_size_self](ReturnLimitSize.lean#L51)

Theorem

```lean
theorem lim_size_self (s : Start R E F O) (a : T x z') (sz : SquareValue R E F z') :
    lim_size R E F T x z'
```

### [lim_size_batch](ReturnLimitSize.lean#L58)

Theorem

```lean
theorem lim_size_batch (h : rf_law R E O) (s : Start R E F O)
    (a : DistinctAxis Q e) (d : Bridge Q R T) (g : T e E) (fin : Batch U) :
    Batch (fun z => ∃ x, U x ∧ lim_size R E F T x z)
```

## ReturnLimitEscape

### [lim_escape](ReturnLimitEscape.lean#L49)

Theorem

```lean
theorem lim_escape (h : rf_solution Q e K L) (c : lim_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ o x z u v, Origin (Links K) o ∧ ReadQ K o x z ∧ ReadQ L o x z ∧
      K u e z ∧ L v e z ∧ ∀ n, ¬ S n z ∧
        ∀ y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z
```

## ReturnLimitGrowth

### [lim_fresh](ReturnLimitGrowth.lean#L50)

Theorem

```lean
theorem lim_fresh (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (c : lim_table K e) (small : Batch U) (live : ∃ x, U x)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    let L := Dual (Links K) e false
    ∃ W x z u v, cl_larger K U W ∧ nx_stage K L U W ∧ ro_keep (Links K) U W ∧
      W o ∧ W e ∧ W x ∧ W z ∧ W u ∧ W v ∧
      ReadQ K o x z ∧ ReadQ L o x z ∧ K u e z ∧ L v e z ∧
      ¬ U z ∧ ¬ nx_labels K L U z ∧
      ∀ n, ¬ S n z ∧ ¬ nx_labels K L (S n) z ∧
        ∀ y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z
```

## ReturnLimitBreak

### [lim_agrees](ReturnLimitBreak.lean#L50)

Definition

```lean
def lim_agrees (Q : X → X → Prop) (e o : X) (S : Nat → X → Prop) (U : X → Prop) (a : X) :=
  ∀ b, U b → lub_cap Q e o b →
    (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)
```

### [lim_break](ReturnLimitBreak.lean#L57)

Theorem

```lean
theorem lim_break (h : rf_law Q e o) (s : Start Q e f o) (A : Nat → X → Prop)
    (fin : ∀ n, Batch (A n)) (all : ∀ x, ∃ n, A n x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ n x b, A n x → Projective.quadrance Q e true o x b →
        ∀ m, n < m → ∀ z, S m z →
          (NormTest Q e z b ↔ ∀ j w, S j w → NormTest Q e w b)) ∧
      ¬ ∃ a, lub_cap Q e o a ∧ lim_agrees Q e o S (fun _ => True) a
```

## ReturnLimitFinite

### [lim_together](ReturnLimitFinite.lean#L48)

Theorem

```lean
theorem lim_together {P : Nat → X → Prop} {W : X → Prop}
    (event : ∀ z, W z → ∃ n, ∀ m, n ≤ m → P m z)
    (fin : Batch U) (cap : ∀ z, U z → W z) :
    ∃ n, ∀ m, n ≤ m → ∀ z, U z → P m z
```

### [lim_finite](ReturnLimitFinite.lean#L69)

Theorem

```lean
theorem lim_finite (h : rf_law Q e o) (s : Start Q e f o) (A : Nat → X → Prop)
    (fin : ∀ n, Batch (A n)) (all : ∀ x, ∃ n, A n x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ U, Batch U → (∀ b, U b → lub_cap Q e o b) →
        ∃ n, ∀ m, n ≤ m → ∀ a, S m a → lim_agrees Q e o S U a) ∧
      ¬ ∃ a, lub_cap Q e o a ∧ lim_agrees Q e o S (fun _ => True) a
```

## ReturnLimitHistory

### [lim_failure](ReturnLimitHistory.lean#L50)

Definition

```lean
def lim_failure (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop) :=
  ∃ S : Nat → X → Prop, lim_sequence S ∧
    (∀ n z, S n z → ∃ x, ReadQ K o x z ∧ ReadQ L o x z) ∧
    (∀ n z w, S n z → S (n+1) w → NormLess (Links K) e z w) ∧
    (∀ U, Batch U → (∀ b, U b → lub_cap (Links K) e o b) →
      ∃ n a x m, S n a ∧ ReadQ K o x a ∧ ReadQ L o x a ∧
        lim_agrees (Links K) e o S U a ∧
        ∀ j, m ≤ j → A j o ∧ A j e ∧ A j x ∧ A j a ∧ ∀ b, U b → A j b) ∧
    ¬ ∃ a, lub_cap (Links K) e o a ∧ lim_agrees (Links K) e o S (fun _ => True) a
```

### [lim_history](ReturnLimitHistory.lean#L60)

Theorem

```lean
theorem lim_history {A : Nat → X → Prop} (j : cu_history K L e f o A) :
    lim_failure K L e o A
```

## ReturnLimitBinary

### [lim_binary](ReturnLimitBinary.lean#L48)

Theorem

```lean
theorem lim_binary (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ox : NormLess Q e o x) :
    lim_wlpo ↔ ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) →
      ∃ a, lub_upper Q e f (lub_binary o x (∃ n, P n)) a ∧
        ∀ b, lub_upper Q e f (lub_binary o x (∃ n, P n)) b → NormBelow Q e f a b
```

### [lim_strict_logic](ReturnLimitBinary.lean#L65)

Theorem

```lean
theorem lim_strict_logic (h : rf_law Q e o) (s : Start Q e f o)
    (r : lim_strict Q e f o) : lim_wlpo
```

## ReturnLimitSplit

### [lim_checked](ReturnLimitSplit.lean#L49)

Definition

```lean
def lim_checked (Q : X → X → Prop) (e o : X) :=
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest Q e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest Q e z w) →
    (∀ b, lub_cap Q e o b → (∀ n z, S n z → NormTest Q e z b) ∨
      ¬ (∀ n z, S n z → NormTest Q e z b)) →
    ∃ a, lub_cap Q e o a ∧ ∀ b, lub_cap Q e o b →
      (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)
```

### [lim_ready](ReturnLimitSplit.lean#L60)

Definition

```lean
def lim_ready (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lim_checked (Links K) e o
```

### [lim_or_all](ReturnLimitSplit.lean#L63)

Theorem

```lean
theorem lim_or_all (w : lim_wlpo) (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) :
    (∀ n, P n) ∨ ¬ (∀ n, P n)
```

### [lim_decide](ReturnLimitSplit.lean#L72)

Theorem

```lean
theorem lim_decide (h : rf_solution Q e K L) (z : Origin (Links K) o)
    (a : lub_cap (Links K) e o x) (b : lub_cap (Links K) e o y) :
    NormTest (Links K) e x y ∨ ¬ NormTest (Links K) e x y
```

### [lim_trans](ReturnLimitSplit.lean#L87)

Theorem

```lean
theorem lim_trans (h : rf_solution Q e K L) (xy : NormTest (Links K) e x y)
    (yz : NormTest (Links K) e y z) : NormTest (Links K) e x z
```

### [lim_split](ReturnLimitSplit.lean#L102)

Theorem

```lean
theorem lim_split (h : rf_solution Q e K L) :
    lim_table K e ↔ lim_ready K e ∧ lim_wlpo
```

### [lim_full_split](ReturnLimitSplit.lean#L122)

Theorem

```lean
theorem lim_full_split (h : rf_solution Q e K L) :
    lub_table K e ↔ lim_ready K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnLimitJoint

### [lim_joint](ReturnLimitJoint.lean#L49)

Definition

```lean
def lim_joint (K L : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance (Links K) e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest (Links K) e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest (Links K) e z w) →
    ∃ a x y, K x e a ∧ L y e a ∧ lub_cap (Links K) e o a ∧ ∀ b, lub_cap (Links K) e o b →
      (NormTest (Links K) e a b ↔ ∀ n z, S n z → NormTest (Links K) e z b)
```

### [lim_joint_iff](ReturnLimitJoint.lean#L59)

Theorem

```lean
theorem lim_joint_iff (h : rf_solution Q e K L) :
    lim_joint K L e ↔ lim_table K e
```

### [lim_unready](ReturnLimitJoint.lean#L77)

Theorem

```lean
theorem lim_unready {A : Nat → X → Prop} (j : cu_history K L e f o A) :
    ¬ lim_ready K e
```

### [lim_two](ReturnLimitJoint.lean#L101)

Theorem

```lean
theorem lim_two :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      lim_failure K L e o S ∧ lim_failure C D E O A ∧ ¬ lim_ready K e ∧ ¬ lim_ready C E
```

## ReturnLimitRecord

### [lim_record](ReturnLimitRecord.lean#L49)

Theorem

```lean
theorem lim_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (lim_table K e ↔ lim_ready K e ∧ lim_wlpo) ∧
       (lim_joint K L e ↔ lim_table K e) ∧
       (lim_table K e → cb_target K e) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D → lim_table K e →
         (lim_table C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
            (∀ y, ∃ x, G x y) ∧ ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
