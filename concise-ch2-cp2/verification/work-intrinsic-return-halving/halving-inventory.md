# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [halving-audit.json](halving-audit.json).

## ReturnHalfBase

### [hr_hit](ReturnHalfBase.lean#L47)

Definition

```lean
def hr_hit (Q : X → X → Prop) (e o : X) :=
  ∀ D, dy_chain Q e o D → ∃ x, dy_common Q e D x
```

### [hr_single](ReturnHalfBase.lean#L51)

Definition

```lean
def hr_single (Q : X → X → Prop) (e o : X) :=
  ∀ D, dy_chain Q e o D → ∀ x y, dy_common Q e D x → dy_common Q e D y → x=y
```

### [hr_bounded](ReturnHalfBase.lean#L55)

Definition

```lean
def hr_bounded (Q : X → X → Prop) (e f : X) :=
  ∀ x, Adjoint Q e f x x → ∃ i, Projective.Mark Q e i ∧ NormBelow Q e f x i
```

### [hr_unbounded](ReturnHalfBase.lean#L59)

Definition

```lean
def hr_unbounded (Q : X → X → Prop) (e f : X) :=
  ∀ x, Adjoint Q e f x x → (∀ i, Projective.Mark Q e i → NormBelow Q e f i x) → False
```

### [hr_listed](ReturnHalfBase.lean#L63)

Definition

```lean
def hr_listed (X : Type) := ∃ g : Nat → X, ∀ x, ∃ n, g n=x
```

### [hr_split](ReturnHalfBase.lean#L65)

Theorem

```lean
theorem hr_split : dy_law Q e o ↔ hr_hit Q e o ∧ hr_single Q e o
```

## ReturnHalfTests

### [hr_finite](ReturnHalfTests.lean#L48)

Definition

```lean
def hr_finite (Q : X → X → Prop) (e o : X) :=
  ∀ D, dy_chain Q e o D → ∀ x y, dy_common Q e D x → y ≠ x →
    ∃ a b, D a b ∧ ¬ dy_in Q e a b y
```

### [hr_lpo](ReturnHalfTests.lean#L53)

Definition

```lean
def hr_lpo : Prop :=
  ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) → (∀ n, ¬ P n) ∨ ∃ n, P n
```

## ReturnHalfDouble

### [hr_unit](ReturnHalfDouble.lean#L46)

Theorem

```lean
theorem hr_unit (s : Start Q e f o) : Projective.Mark Q e e
```

### [hr_raise](ReturnHalfDouble.lean#L53)

Theorem

```lean
theorem hr_raise (s : Start Q e f o) (ie : Plus Q e f i e j) : NormLess Q e i j
```

### [hr_bound_excludes](ReturnHalfDouble.lean#L58)

Theorem

```lean
theorem hr_bound_excludes (s : Start Q e f o) (bound : hr_bounded Q e f) :
    hr_unbounded Q e f
```

### [hr_double](ReturnHalfDouble.lean#L69)

Theorem

```lean
theorem hr_double (s : Start Q e f o) (dd : Plus Q e f d d w)
    (mi : Projective.Mark Q e i) (wi : Times Q e f w i e) :
    ∃ j, Projective.Mark Q e j ∧ Plus Q e f i i j ∧ Times Q e f d j e
```

### [hr_half](ReturnHalfDouble.lean#L81)

Theorem

```lean
theorem hr_half (s : Start Q e f o) (step : dy_step Q e a b u v)
    (aw : Plus Q e f a w b) :
    ∃ d, Plus Q e f u d v ∧ Plus Q e f d d w
```

## ReturnHalfSpan

### [hr_span](ReturnHalfSpan.lean#L48)

Theorem

```lean
theorem hr_span (s : Start Q e f o) (chain : dy_chain Q e o D)
    (mk : Projective.Mark Q e i) :
    ∃ a b w m, D a b ∧ Plus Q e f a w b ∧ Times Q e f w m e ∧
      Projective.Mark Q e m ∧ NormBelow Q e f e m ∧ NormBelow Q e f i m
```

### [hr_gap_pos](ReturnHalfSpan.lean#L74)

Theorem

```lean
theorem hr_gap_pos (s : Start Q e f o) (lt : NormLess Q e x y)
    (xd : Plus Q e f x d y) : NormLess Q e o d
```

### [hr_gap_le](ReturnHalfSpan.lean#L83)

Theorem

```lean
theorem hr_gap_le (s : Start Q e f o) (ix : dy_in Q e a b x) (iy : dy_in Q e a b y)
    (xd : Plus Q e f x d y) (aw : Plus Q e f a w b) : NormBelow Q e f d w
```

## ReturnHalfZero

### [hr_zero_chain](ReturnHalfZero.lean#L49)

Theorem

```lean
theorem hr_zero_chain (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ D, dy_chain Q e o D ∧ dy_common Q e D o ∧
      ∀ a b, D a b → a=o ∧ NormLess Q e o b ∧
        ∃ i, Projective.Mark Q e i ∧ Times Q e f b i e
```

## ReturnHalfDecide

### [hr_decide](ReturnHalfDecide.lean#L49)

Theorem

```lean
theorem hr_decide (h : rf_law Q e o) (s : Start Q e f o) (y : X) :
    dy_in Q e o e y ∨ ¬ dy_in Q e o e y
```

## ReturnHalfDistance

### [hr_member](ReturnHalfDistance.lean#L47)

Theorem

```lean
theorem hr_member (s : Start Q e f o) (hx : dy_in Q e o e x) : Adjoint Q e f x x
```

### [hr_distance](ReturnHalfDistance.lean#L52)

Theorem

```lean
theorem hr_distance (s : Start Q e f o) (chain : dy_chain Q e o D)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (lt : NormLess Q e x y) :
    ∃ t, Adjoint Q e f t t ∧ ∀ i, Projective.Mark Q e i →
      ∃ a b, D a b ∧ (dy_in Q e a b x → dy_in Q e a b y → NormBelow Q e f i t)
```

### [hr_pair_bound](ReturnHalfDistance.lean#L69)

Theorem

```lean
theorem hr_pair_bound (h : rf_law Q e o) (s : Start Q e f o) (chain : dy_chain Q e o D)
    (hx : dy_in Q e o e x) (hy : dy_in Q e o e y) (ne : y ≠ x) :
    ∃ t, Adjoint Q e f t t ∧ ∀ i, Projective.Mark Q e i →
      ∃ a b, D a b ∧ (dy_in Q e a b x → dy_in Q e a b y → NormBelow Q e f i t)
```

### [hr_single_of](ReturnHalfDistance.lean#L83)

Theorem

```lean
theorem hr_single_of (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) : hr_single Q e o
```

### [hr_finite_of](ReturnHalfDistance.lean#L97)

Theorem

```lean
theorem hr_finite_of (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) : hr_finite Q e o
```

## ReturnHalfSearch

### [hr_search](ReturnHalfSearch.lean#L49)

Theorem

```lean
theorem hr_search (s : Start Q e f o) (hit : hr_hit Q e o) (sep : hr_finite Q e o) :
    hr_lpo
```

## ReturnHalfBridge

### [hr_common_bridge](ReturnHalfBridge.lean#L50)

Theorem

```lean
theorem hr_common_bridge {B : Y → Y → Prop}
    (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (i : T x x') :
    dy_common Q e (fun l m => ∃ r t, T l r ∧ T m t ∧ B r t) x ↔
      dy_common R E B x'
```

### [hr_common_equal](ReturnHalfBridge.lean#L67)

Theorem

```lean
theorem hr_common_equal {B : Y → Y → Prop}
    (b : DistinctAxis R E) (d : Bridge Q R T) (chain : dy_chain R E O B)
    (hit : dy_common R E B x') (i : T x x') (j : T y y') (eq : y=x) : y'=x'
```

### [hr_hit_forward](ReturnHalfBridge.lean#L73)

Theorem

```lean
theorem hr_hit_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_hit Q e o) : hr_hit R E O
```

### [hr_single_forward](ReturnHalfBridge.lean#L80)

Theorem

```lean
theorem hr_single_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_single Q e o) :
    hr_single R E O
```

### [hr_finite_forward](ReturnHalfBridge.lean#L90)

Theorem

```lean
theorem hr_finite_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_finite Q e o) :
    hr_finite R E O
```

### [hr_incident](ReturnHalfBridge.lean#L104)

Definition

```lean
def hr_incident (Q : X → X → Prop) : Prop :=
  ∃ a o, DistinctAxis Q a ∧ po_unit_row Q a ∧
    Origin (po_core Q) o ∧ hr_hit (po_core Q) a o
```

### [hr_on](ReturnHalfBridge.lean#L110)

Theorem

```lean
theorem hr_on (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    hr_incident Q ↔ hr_hit R E O
```

## ReturnHalfThermal

### [hr_fixed_iff](ReturnHalfThermal.lean#L48)

Theorem

```lean
theorem hr_fixed_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : Range.Unique K ↔ hr_bounded (Links K) e f
```

### [hr_thermal](ReturnHalfThermal.lean#L60)

Theorem

```lean
theorem hr_thermal (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_bounded (Links K) e f ∧ b < a
```

### [hr_thermal_iff](ReturnHalfThermal.lean#L65)

Theorem

```lean
theorem hr_thermal_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rg_decays K e f 3 2 ↔ hr_bounded (Links K) e f
```

## ReturnHalfSeparation

### [hr_single_iff](ReturnHalfSeparation.lean#L50)

Theorem

```lean
theorem hr_single_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔ hr_unbounded Q e f
```

### [hr_finite_iff](ReturnHalfSeparation.lean#L69)

Theorem

```lean
theorem hr_finite_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_finite Q e o ↔ hr_bounded Q e f
```

### [hr_radial](ReturnHalfSeparation.lean#L88)

Theorem

```lean
theorem hr_radial (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    Range.Unique K ↔ hr_finite (Links K) e o
```

### [hr_cooling](ReturnHalfSeparation.lean#L93)

Theorem

```lean
theorem hr_cooling (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_finite (Links K) e o ∧ b < a
```

## ReturnHalfFrame

### [hr_frame](ReturnHalfFrame.lean#L49)

Theorem

```lean
theorem hr_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    Range.Unique K ↔ hr_finite R E O
```

### [hr_dy_frame](ReturnHalfFrame.lean#L63)

Theorem

```lean
theorem hr_dy_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_incidence Q ↔ dy_law R E O
```

### [hr_hit_iff](ReturnHalfFrame.lean#L67)

Theorem

```lean
theorem hr_hit_iff (h : rf_solution Q e K L) (uniq : Range.Unique K) :
    hr_incident Q ↔ dy_incidence Q
```

## ReturnHalfLogic

### [hr_lpo_bound](ReturnHalfLogic.lean#L49)

Theorem

```lean
theorem hr_lpo_bound (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) (lp : hr_lpo) : hr_bounded Q e f
```

### [hr_logic](ReturnHalfLogic.lean#L69)

Theorem

```lean
theorem hr_logic (h : rf_solution Q e K L) :
    (hr_incident Q ∧ Range.Unique K) ↔ (dy_incidence Q ∧ hr_lpo)
```

### [hr_cost_iff](ReturnHalfLogic.lean#L81)

Theorem

```lean
theorem hr_cost_iff (h : rf_solution Q e K L) (law : dy_incidence Q) :
    Range.Unique K ↔ hr_lpo
```

### [hr_scale_cost](ReturnHalfLogic.lean#L88)

Theorem

```lean
theorem hr_scale_cost (r : ReturnsAt K e f o) (h : rf_solution Q e K L)
    (law : dy_incidence Q) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_lpo ∧ b < a
```

## ReturnHalfShort

### [hr_positive_add](ReturnHalfShort.lean#L46)

Theorem

```lean
theorem hr_positive_add (s : Start Q e f o) (od : NormLess Q e o d)
    (ad : Plus Q e f a d b) : NormLess Q e a b
```

### [hr_short](ReturnHalfShort.lean#L53)

Theorem

```lean
theorem hr_short (s : Start Q e f o) (bound : hr_bounded Q e f)
    (chain : dy_chain Q e o D) (od : NormLess Q e o d) :
    ∃ x y r z t, D x y ∧ Plus Q e f x r y ∧ Plus Q e f r r z ∧
      Plus Q e f z r t ∧ NormLess Q e t d
```

## ReturnHalfBracket

### [hr_bracket](ReturnHalfBracket.lean#L51)

Theorem

```lean
theorem hr_bracket (h : rf_law Q e o) (s : Start Q e f o)
    (oa : NormBelow Q e f o a) (ae : NormLess Q e a e) :
    ∃ W, dy_path Q e o W ∧ ∀ n x y, W n x y → ∃ u b v c,
      Times Q e f x x u ∧ Times Q e f u x b ∧ Times Q e f y y v ∧ Times Q e f v y c ∧
      NormBelow Q e f b a ∧ NormLess Q e a c
```

## ReturnHalfCubeGap

### [hr_cube_gap](ReturnHalfCubeGap.lean#L48)

Theorem

```lean
theorem hr_cube_gap (s : Start Q e f o) (ix : dy_in Q e o e x) (iy : dy_in Q e o e y)
    (xy : NormLess Q e x y) (xd : Plus Q e f x d y)
    (xx : Times Q e f x x u) (ux : Times Q e f u x a)
    (yy : Times Q e f y y v) (vy : Times Q e f v y b)
    (dd : Plus Q e f d d z) (zd : Plus Q e f z d t)
    (ar : Plus Q e f a r b) : NormBelow Q e f r t
```

## ReturnHalfColumns

### [hr_columns](ReturnHalfColumns.lean#L49)

Theorem

```lean
theorem hr_columns (h : rf_law Q e o) (s : Start Q e f o) (ox : NormLess Q e o x)
    (xx : Times Q e f x x y) (yx : Times Q e f y x z) :
    (∃ a, Dual Q e true a e z) ∧ (∃ b, Dual Q e false b e z)
```

## ReturnHalfDense

### [hr_dense](ReturnHalfDense.lean#L52)

Theorem

```lean
theorem hr_dense (h : rf_law Q e o) (s : Start Q e f o) (bound : hr_bounded Q e f)
    (oa : NormBelow Q e f o a) (ab : NormLess Q e a b) (be : NormBelow Q e f b e) :
    ∃ c, NormLess Q e a c ∧ NormLess Q e c b ∧
      (∃ l, Dual Q e true l e c) ∧ (∃ r, Dual Q e false r e c)
```

## ReturnHalfFinite

### [hr_local](ReturnHalfFinite.lean#L47)

Definition

```lean
def hr_local (K L : X → X → X → Prop) (e : X) (D : X → X → Prop) :=
  ∀ U : X × X → Prop, Batch U → (∀ a b, U (a,b) → D a b) →
    ∃ c u v, K u e c ∧ L v e c ∧
      ∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b
```

### [hr_return](ReturnHalfFinite.lean#L54)

Definition

```lean
def hr_return (K L : X → X → X → Prop) (e o : X) :=
  ∀ D, dy_chain (Links K) e o D → hr_local K L e D →
    ∃ c u v, K u e c ∧ L v e c ∧ dy_common (Links K) e D c
```

### [hr_smallest](ReturnHalfFinite.lean#L59)

Theorem

```lean
theorem hr_smallest (s : Start Q e f o) (d : dy_chain Q e o D)
    (U : X × X → Prop) (small : Batch U) (sub : ∀ a b, U (a,b) → D a b) :
    ∃ x y, D x y ∧ ∀ a b, U (a,b) → NormBelow Q e f a x ∧ NormBelow Q e f y b
```

## ReturnHalfReply

### [hr_reply](ReturnHalfReply.lean#L49)

Theorem

```lean
theorem hr_reply (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (bound : hr_bounded (Links K) e f)
    (d : dy_chain (Links K) e o D) (live : ∀ a b, D a b → NormLess (Links K) e a b)
    (U : X × X → Prop) (small : Batch U) (sub : ∀ a b, U (a,b) → D a b) :
    ∃ c u v x, K u e c ∧ L v e c ∧ ReadQ K o x c ∧ ReadQ L o x c ∧
      ∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b
```

### [hr_local_of](ReturnHalfReply.lean#L71)

Theorem

```lean
theorem hr_local_of (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (bound : hr_bounded (Links K) e f)
    (d : dy_chain (Links K) e o D) (live : ∀ a b, D a b → NormLess (Links K) e a b) :
    hr_local K L e D
```

### [hr_live](ReturnHalfReply.lean#L79)

Theorem

```lean
theorem hr_live (s : Start (Links K) e f o) (local' : hr_local K L e D) :
    ∀ a b, D a b → NormLess (Links K) e a b
```

## ReturnHalfSelection

### [hr_return_iff](ReturnHalfSelection.lean#L48)

Theorem

```lean
theorem hr_return_iff (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (uniq : Range.Unique K) :
    hr_return K L e o ↔ hr_incident Q
```

### [hr_class](ReturnHalfSelection.lean#L79)

Theorem

```lean
theorem hr_class (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (hit : hr_incident Q) (uniq : Range.Unique K) :
    (hr_incident R ∧ Range.Unique C) ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

### [hr_joint_iff](ReturnHalfSelection.lean#L88)

Theorem

```lean
theorem hr_joint_iff (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) :
    (hr_return K L e o ∧ rg_decays K e f 3 2) ↔ (dy_incidence Q ∧ hr_lpo)
```

## ReturnHalfAvoid

### [hr_repeat](ReturnHalfAvoid.lean#L48)

Theorem

```lean
theorem hr_repeat : ∃ k : Nat → Nat, ∀ n, ∃ j, k j=n ∧ k (j+1)=n
```

### [hr_avoid](ReturnHalfAvoid.lean#L65)

Theorem

```lean
theorem hr_avoid (h : rf_law Q e o) (s : Start Q e f o) (S : Nat → X → Prop)
    (seq : lim_sequence S) (fixed : ∀ n x, S n x → Adjoint Q e f x x) :
    ∃ W, dy_path Q e o W ∧
      ∀ n x, S n x → ∃ j a b, W j a b ∧ ¬ dy_in Q e a b x
```

## ReturnHalfEmpty

### [hr_missed](ReturnHalfEmpty.lean#L49)

Theorem

```lean
theorem hr_missed (h : rf_law Q e o) (s : Start Q e f o) (g : Nat → X) :
    ∃ D, dy_chain Q e o D ∧ ∀ x, dy_common Q e D x →
      (∃ y, Projective.quadrance Q e true o y x) ∧
        ∀ n, ¬ Projective.quadrance Q e true o (g n) x
```

### [hr_escape](ReturnHalfEmpty.lean#L82)

Theorem

```lean
theorem hr_escape (h : rf_law Q e o) (s : Start Q e f o)
    (hit : hr_hit Q e o) (g : Nat → X) : ∃ x, ∀ n, x ≠ g n
```

### [hr_empty](ReturnHalfEmpty.lean#L90)

Theorem

```lean
theorem hr_empty (h : rf_law Q e o) (s : Start Q e f o) (listed : hr_listed X) :
    ∃ D, dy_chain Q e o D ∧ ∀ x, ¬ dy_common Q e D x
```

## ReturnHalfMiss

### [hr_miss_all](ReturnHalfMiss.lean#L49)

Theorem

```lean
theorem hr_miss_all (h : rf_law Q e o) (s : Start Q e f o) (listed : hr_listed X) :
    ∃ D, dy_chain Q e o D ∧ (∀ a b, D a b → NormLess Q e a b) ∧
      ∀ x, ∃ a b, D a b ∧ ¬ dy_in Q e a b x
```

## ReturnHalfTrials

### [hr_endpoints](ReturnHalfTrials.lean#L47)

Theorem

```lean
theorem hr_endpoints (U : X × X → Prop) (small : Batch U) :
    ∃ V : X → Prop, Batch V ∧ ∀ a b, U (a,b) → V a ∧ V b
```

### [hr_trials](ReturnHalfTrials.lean#L66)

Definition

```lean
def hr_trials (K L : X → X → X → Prop) (e o : X) (S : Nat → X → Prop) (D : X → X → Prop) :=
  ∀ U : X × X → Prop, Batch U → (∀ a b, U (a,b) → D a b) →
    ∃ c u v x m, K u e c ∧ L v e c ∧ ReadQ K o x c ∧ ReadQ L o x c ∧
      (∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b) ∧
      ∀ n, m ≤ n → S n o ∧ S n e ∧ S n c ∧ S n u ∧ S n v ∧ S n x ∧
        ∀ a b, U (a,b) → S n a ∧ S n b
```

### [hr_history](ReturnHalfTrials.lean#L73)

Theorem

```lean
theorem hr_history {S : Nat → X → Prop} (j : cu_history K L e f o S)
    (bound : hr_bounded (Links K) e f) (d : dy_chain (Links K) e o D)
    (live : ∀ a b, D a b → NormLess (Links K) e a b) :
    hr_trials K L e o S D
```

## ReturnHalfGap

### [hr_gap](ReturnHalfGap.lean#L50)

Definition

```lean
def hr_gap (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop) :=
  cu_history K L e f o S ∧ Range.Unique K ∧
    (∀ a b : Nat, 1 ≤ b → (rg_decays K e f a b ↔ b < a)) ∧
    hr_single (Links K) e o ∧ hr_finite (Links K) e o ∧
    ¬ hr_incident (Links K) ∧ ¬ hr_return K L e o ∧
    ∃ D, dy_chain (Links K) e o D ∧ hr_local K L e D ∧ hr_trials K L e o S D ∧
      ∀ c, ∃ a b, D a b ∧ ¬ dy_in (Links K) e a b c
```

### [hr_failure](ReturnHalfGap.lean#L58)

Theorem

```lean
theorem hr_failure {S : Nat → X → Prop} (j : cu_history K L e f o S)
    (bound : hr_bounded (Links K) e f) (listed : hr_listed X) :
    hr_gap K L e f o S
```

## ReturnHalfField

### [hr_listing_of](ReturnHalfField.lean#L48)

Theorem

```lean
theorem hr_listing_of (l : Listing X) : hr_listed X
```

### [hr_field](ReturnHalfField.lean#L54)

Theorem

```lean
theorem hr_field {F₀ : Type} [Fld F₀] (fix : ∀ x : F₀, x†=x)
    (bound : ∀ x : F₀, ∃ n, Mesh.Square (Mesh.count F₀ n + -x)) :
    letI
```

## ReturnHalfTower

### [hr_tower_count](ReturnHalfTower.lean#L49)

Theorem

```lean
theorem hr_tower_count (T : Tower) (m n : Nat) :
    letI
```

### [hr_tower](ReturnHalfTower.lean#L62)

Theorem

```lean
theorem hr_tower (A : Floor) :
    let T := cu_series A
    letI
```

## ReturnHalfFirst

### [hr_without](ReturnHalfFirst.lean#L51)

Theorem

```lean
theorem hr_without :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X
```

## ReturnHalfSecond

### [hr_history_field](ReturnHalfSecond.lean#L51)

Theorem

```lean
theorem hr_history_field {B : Type} [Fld B] (real : ∀ a : B, Fld.conj a = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one)
    (l : Listing B) (bound : ∀ a : B, ∃ n, Mesh.Square (Mesh.count B n + -a)) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X
```

### [hr_with](ReturnHalfSecond.lean#L75)

Theorem

```lean
theorem hr_with :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X
```

## ReturnHalfRecord

### [hr_counter](ReturnHalfRecord.lean#L52)

Theorem

```lean
theorem hr_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D)
```

### [hr_record](ReturnHalfRecord.lean#L66)

Theorem

```lean
theorem hr_record (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (Range.Unique K ↔ hr_finite (Links K) e o) ∧
       (∀ a b : Nat, 1 ≤ b → (rg_decays K e f a b ↔ hr_finite (Links K) e o ∧ b < a)) ∧
       ((hr_return K L e o ∧ rg_decays K e f 3 2) ↔ (dy_incidence Q ∧ hr_lpo)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
