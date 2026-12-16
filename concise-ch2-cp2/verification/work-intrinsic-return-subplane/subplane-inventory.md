# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [subplane-audit.json](subplane-audit.json).

## ReturnSubplaneBase

### [gp_axis](ReturnSubplaneBase.lean#L48)

Definition

```lean
def gp_axis (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) : Prop :=
  cx_ring Q e f R E F (Radial Q e) (fun y => ∃ x, T x y) T ∧
  (∀ {x y}, T x y → Radial R E y) ∧
  (∀ {x y a b}, T x a → T y b → (Adjoint Q e f x y ↔ Adjoint R E F a b)) ∧
  T e E ∧ (∀ {x y z}, T x y → T x z → y=z) ∧ (∀ {x y z}, T x z → T y z → x=y)
```

### [gp_grid](ReturnSubplaneBase.lean#L56)

Definition

```lean
def gp_grid (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∃ a b c d, Grid Q e f a b x ∧ Grid R E F c d y ∧ T a c ∧ T b d
```

### [gp_left](ReturnSubplaneBase.lean#L60)

Theorem

```lean
theorem gp_left (m : gp_axis Q e f R E F T) (i : T x x') : Radial Q e x
```

### [gp_right](ReturnSubplaneBase.lean#L62)

Theorem

```lean
theorem gp_right (m : gp_axis Q e f R E F T) (i : T x x') : Radial R E x'
```

### [gp_one](ReturnSubplaneBase.lean#L64)

Theorem

```lean
theorem gp_one (m : gp_axis Q e f R E F T) : T e E
```

### [gp_single](ReturnSubplaneBase.lean#L66)

Theorem

```lean
theorem gp_single (m : gp_axis Q e f R E F T) (i : T x x') (j : T x y') : x'=y'
```

### [gp_inj](ReturnSubplaneBase.lean#L69)

Theorem

```lean
theorem gp_inj (m : gp_axis Q e f R E F T) (i : T x x') (j : T y x') : x=y
```

### [gp_total](ReturnSubplaneBase.lean#L72)

Theorem

```lean
theorem gp_total (m : gp_axis Q e f R E F T) (rx : Radial Q e x) :
    ∃ y, T x y
```

### [gp_add](ReturnSubplaneBase.lean#L75)

Theorem

```lean
theorem gp_add (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') (l : T z z') :
    Plus Q e f x y z ↔ Plus R E F x' y' z'
```

### [gp_mul](ReturnSubplaneBase.lean#L78)

Theorem

```lean
theorem gp_mul (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') (l : T z z') :
    Times Q e f x y z ↔ Times R E F x' y' z'
```

### [gp_star](ReturnSubplaneBase.lean#L81)

Theorem

```lean
theorem gp_star (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') :
    Adjoint Q e f x y ↔ Adjoint R E F x' y'
```

## ReturnSubplaneZero

### [gp_zero](ReturnSubplaneZero.lean#L46)

Theorem

```lean
theorem gp_zero (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    T o O
```

### [gp_origin](ReturnSubplaneZero.lean#L56)

Theorem

```lean
theorem gp_origin (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') : Origin Q x ↔ Origin R x'
```

## ReturnSubplaneLift

### [gp_lift_includes](ReturnSubplaneLift.lean#L47)

Theorem

```lean
theorem gp_lift_includes (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) (xx : T x x') :
    cx_lift Q e f i R E F I T x x'
```

### [gp_lift_phase](ReturnSubplaneLift.lean#L55)

Theorem

```lean
theorem gp_lift_phase (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    cx_lift Q e f i R E F I T i I
```

### [gp_lift_coeff](ReturnSubplaneLift.lean#L66)

Theorem

```lean
theorem gp_lift_coeff (m : ge_match Q e f o R E F O T)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') (tu : T u u') (tv : T v v')
    (h : CartesianProduct Q e f a b c d u v) :
    CartesianProduct R E F a' b' c' d' u' v'
```

### [gp_lift_sum](ReturnSubplaneLift.lean#L81)

Theorem

```lean
theorem gp_lift_sum (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (cx_lift Q e f i R E F I T) (Plus Q e f) (Plus R E F)
```

### [gp_lift_product](ReturnSubplaneLift.lean#L90)

Theorem

```lean
theorem gp_lift_product (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (cx_lift Q e f i R E F I T) (Times Q e f) (Times R E F)
```

### [gp_lift_star](ReturnSubplaneLift.lean#L102)

Theorem

```lean
theorem gp_lift_star (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T y y')
    (k : Adjoint Q e f x y) : Adjoint R E F x' y'
```

### [gp_lift_single](ReturnSubplaneLift.lean#L115)

Theorem

```lean
theorem gp_lift_single (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T x y') :
    x' = y'
```

### [gp_lift_total](ReturnSubplaneLift.lean#L127)

Theorem

```lean
theorem gp_lift_total (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T)
    (rx : Radial Q e x) : ∃ y, cx_lift Q e f i R E F I T x y
```

### [gp_lift_start](ReturnSubplaneLift.lean#L138)

Theorem

```lean
theorem gp_lift_start (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T) :
    gp_axis Q e f R E F (cx_lift Q e f i R E F I T)
```

### [gp_lift_range](ReturnSubplaneLift.lean#L157)

Theorem

```lean
theorem gp_lift_range (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (m : ge_match Q e f o R E F O T) (y : Y) :
    (∃ x, cx_lift Q e f i R E F I T x y) ↔
      ∃ a b, Cartesian R E F I y a b ∧ cb_constructible R E F O a ∧
        cb_constructible R E F O b
```

### [gp_lift_fixed_image](ReturnSubplaneLift.lean#L174)

Theorem

```lean
theorem gp_lift_fixed_image (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T)
    (fy : Adjoint R E F y' y') :
    (∃ x, cx_lift Q e f i R E F I T x y') ↔ cb_constructible R E F O y'
```

## ReturnSubplaneRigidityFixed

### [gp_rigid_positive](ReturnSubplaneRigidityFixed.lean#L50)

Theorem

```lean
theorem gp_rigid_positive (m : gp_axis Q e f R E F T)
    (i : T x x') (sq : SquareValue Q e f x) : SquareValue R E F x'
```

### [gp_rigid_common](ReturnSubplaneRigidityFixed.lean#L59)

Theorem

```lean
theorem gp_rigid_common (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (hx : cb_constructible Q e f o x) : ∃ y, T x y ∧ W x y
```

### [gp_rigid_fixed](ReturnSubplaneRigidityFixed.lean#L103)

Theorem

```lean
theorem gp_rigid_fixed (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (ax : Adjoint Q e f x x) (y : Y) : T x y ↔ W x y
```

### [gp_rigid_phase](ReturnSubplaneRigidityFixed.lean#L112)

Theorem

```lean
theorem gp_rigid_phase (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (ph : AxialPhase Q e f o i) (mi : T i I) (ni : W i I)
    (x : X) (y : Y) : T x y ↔ W x y
```

## ReturnSubplaneRigidity

### [gp_rigid_conj](ReturnSubplaneRigidity.lean#L49)

Definition

```lean
def gp_rigid_conj (R : Y → Y → Prop) (E F : Y) (T : X → Y → Prop)
    (x : X) (y : Y) : Prop := ∃ z, T x z ∧ Adjoint R E F z y
```

### [gp_rigid_conjugate](ReturnSubplaneRigidity.lean#L52)

Theorem

```lean
theorem gp_rigid_conjugate (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    gp_axis Q e f R E F (gp_rigid_conj R E F T)
```

### [gp_rigid_phase_map](ReturnSubplaneRigidity.lean#L79)

Theorem

```lean
theorem gp_rigid_phase_map (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (ph : AxialPhase Q e f o i) (mi : T i I) :
    AxialPhase R E F O I
```

### [gp_rigid_conj_image](ReturnSubplaneRigidity.lean#L89)

Theorem

```lean
theorem gp_rigid_conj_image (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (y : Y) :
    (∃ x, gp_rigid_conj R E F T x y) ↔ ∃ x, T x y
```

### [gp_rigid_two](ReturnSubplaneRigidity.lean#L105)

Theorem

```lean
theorem gp_rigid_two (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o) (m : gp_axis Q e f R E F T) :
    gp_axis Q e f R E F (gp_rigid_conj R E F T) ∧
    (∃ i I J, AxialPhase Q e f o i ∧ AxialPhase R E F O I ∧ AxialPhase R E F O J ∧
      I ≠ J ∧ Adjoint R E F I J ∧ Plus R E F I J O ∧
      T i I ∧ gp_rigid_conj R E F T i J ∧ ¬ gp_rigid_conj R E F T i I) ∧
    ∀ W, gp_axis Q e f R E F W →
      (∀ x y, W x y ↔ T x y) ∨ (∀ x y, W x y ↔ gp_rigid_conj R E F T x y)
```

### [gp_rigid_image](ReturnSubplaneRigidity.lean#L132)

Theorem

```lean
theorem gp_rigid_image (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W) (y : Y) :
    (∃ x, W x y) ↔ ∃ x, T x y
```

## ReturnSubplaneGrid

### [gp_grid_total](ReturnSubplaneGrid.lean#L47)

Theorem

```lean
theorem gp_grid_total (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (x : X) :
    ∃ y, gp_grid Q e f R E F T x y
```

### [gp_grid_axis](ReturnSubplaneGrid.lean#L57)

Theorem

```lean
theorem gp_grid_axis (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') :
    gp_grid Q e f R E F T x x'
```

### [gp_grid_left](ReturnSubplaneGrid.lean#L67)

Theorem

```lean
theorem gp_grid_left (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (r : Radial Q e x) : T x x'
```

### [gp_grid_right](ReturnSubplaneGrid.lean#L82)

Theorem

```lean
theorem gp_grid_right (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (r : Radial R E x') : T x x'
```

### [gp_grid_values](ReturnSubplaneGrid.lean#L98)

Theorem

```lean
theorem gp_grid_values (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') :
    ∃ z z', T z z' ∧ Projective.pairing Q e x y z ∧ Projective.pairing R E x' y' z'
```

### [gp_grid_pair](ReturnSubplaneGrid.lean#L120)

Theorem

```lean
theorem gp_grid_pair (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.pairing Q e x y z ↔ Projective.pairing R E x' y' z'
```

### [gp_grid_contact](ReturnSubplaneGrid.lean#L135)

Theorem

```lean
theorem gp_grid_contact (s : Start Q e f o) (l : Radial Q e z) :
    Q e z ↔ Plus Q e f e z o
```

### [gp_grid_edge](ReturnSubplaneGrid.lean#L144)

Theorem

```lean
theorem gp_grid_edge (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') : Q x y ↔ R x' y'
```

## ReturnSubplaneOps

### [gp_plus](ReturnSubplaneOps.lean#L46)

Theorem

```lean
theorem gp_plus (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (k : T z z') :
    Projective.plus Q e x y z ↔ Projective.plus R E x' y' z'
```

### [gp_times](ReturnSubplaneOps.lean#L54)

Theorem

```lean
theorem gp_times (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (k : T z z') :
    Projective.times Q e x y z ↔ Projective.times R E x' y' z'
```

### [gp_conjugate](ReturnSubplaneOps.lean#L62)

Theorem

```lean
theorem gp_conjugate (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') :
    Projective.star Q e x y ↔ Projective.star R E x' y'
```

### [gp_product](ReturnSubplaneOps.lean#L70)

Theorem

```lean
theorem gp_product (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (p : Projective.times Q e x y z) :
    ∃ w, T z w ∧ Projective.times R E x' y' w
```

### [gp_cubed](ReturnSubplaneOps.lean#L77)

Theorem

```lean
theorem gp_cubed (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (p : Cube Q e x z) : ∃ w, T z w ∧ Cube R E x' w
```

### [gp_test](ReturnSubplaneOps.lean#L86)

Theorem

```lean
theorem gp_test (m : gp_axis Q e f R E F T)
    (a : AxisValue Q e U) (b : AxisValue R E V)
    (forward : ∀ {v w}, T v w → U v → V w) (l : T z z') :
    U z ↔ V z'
```

## ReturnSubplaneForms

### [gp_form](ReturnSubplaneForms.lean#L47)

Theorem

```lean
theorem gp_form (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.form Q e sign x y z ↔ Projective.form R E sign x' y' z'
```

### [gp_form_axis](ReturnSubplaneForms.lean#L60)

Theorem

```lean
theorem gp_form_axis (s : Start Q e f o) {sign : Bool} (a : Projective.form Q e sign x y z) :
    Radial Q e z
```

### [gp_denom](ReturnSubplaneForms.lean#L65)

Theorem

```lean
theorem gp_denom (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.denom Q e sign x y z ↔ Projective.denom R E sign x' y' z'
```

### [gp_domain](ReturnSubplaneForms.lean#L79)

Theorem

```lean
theorem gp_domain (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') :
    Projective.domain Q e sign x y ↔ Projective.domain R E sign x' y'
```

## ReturnSubplaneDual

### [gp_dual](ReturnSubplaneDual.lean#L46)

Theorem

```lean
theorem gp_dual (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Dual Q e sign x y z ↔ Dual R E sign x' y' z'
```

### [gp_dual_axis](ReturnSubplaneDual.lean#L67)

Theorem

```lean
theorem gp_dual_axis (s : Start Q e f o) {sign : Bool}
    (d : Dual Q e sign x y z) : Radial Q e z
```

### [gp_table](ReturnSubplaneDual.lean#L73)

Theorem

```lean
theorem gp_table (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ir_carry (gp_grid Q e f R E F T) K C
```

### [gp_labels](ReturnSubplaneDual.lean#L87)

Theorem

```lean
theorem gp_labels (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ∀ w, C x' y' w ↔ ∃ z, K x y z ∧ T z w
```

## ReturnSubplaneMetric

### [gp_measured](ReturnSubplaneMetric.lean#L46)

Theorem

```lean
theorem gp_measured (s : Start Q e f o) {sign : Bool}
    (a : Projective.metric Q e sign x y q u) : Projective.domain Q e sign x y
```

### [gp_measure](ReturnSubplaneMetric.lean#L54)

Theorem

```lean
theorem gp_measure (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (a : Projective.metric Q e sign x y q u) :
    ∃ v w, T q v ∧ T u w ∧ Projective.metric R E sign x' y' v w
```

### [gp_metric_range](ReturnSubplaneMetric.lean#L71)

Theorem

```lean
theorem gp_metric_range (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') :
    Projective.metric R E sign x' y' q' t' ↔
    ∃ a b, Projective.metric Q e sign x y a b ∧ T a q' ∧ T b t'
```

## ReturnSubplaneMeasure

### [gp_quadrance](ReturnSubplaneMeasure.lean#L46)

Theorem

```lean
theorem gp_quadrance (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool) :
    ir_carry (gp_grid Q e f R E F T)
      (Projective.quadrance Q e sign) (Projective.quadrance R E sign)
```

### [gp_spread](ReturnSubplaneMeasure.lean#L61)

Theorem

```lean
theorem gp_spread (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool) :
    ir_carry (gp_grid Q e f R E F T)
      (Projective.spread Q e sign) (Projective.spread R E sign)
```

## ReturnSubplaneLogic

### [gp_logic_plus](ReturnSubplaneLogic.lean#L48)

Theorem

```lean
theorem gp_logic_plus :
    ir_carry (gp_grid Q e f R E F T) (Projective.plus Q e) (Projective.plus R E)
```

### [gp_logic_times](ReturnSubplaneLogic.lean#L59)

Theorem

```lean
theorem gp_logic_times :
    ir_carry (gp_grid Q e f R E F T) (Projective.times Q e) (Projective.times R E)
```

### [gp_logic_sum](ReturnSubplaneLogic.lean#L72)

Theorem

```lean
theorem gp_logic_sum (i : T x x') (j : T y y')
    (h : Projective.plus R E x' y' z') :
    ∃ z, T z z' ∧ Projective.plus Q e x y z
```

### [gp_logic_product](ReturnSubplaneLogic.lean#L83)

Theorem

```lean
theorem gp_logic_product (i : T x x') (j : T y y')
    (h : Projective.times R E x' y' z') :
    ∃ z, T z z' ∧ Projective.times Q e x y z
```

### [gp_logic_forward](ReturnSubplaneLogic.lean#L95)

Theorem

```lean
theorem gp_logic_forward (i : T x x') (h : Projective.exponent Q e x y z) :
    ∃ a b, T y a ∧ T z b ∧ Projective.exponent R E x' a b
```

### [gp_logic_reverse](ReturnSubplaneLogic.lean#L108)

Theorem

```lean
theorem gp_logic_reverse (i : T x x') (h : Projective.exponent R E x' y' z') :
    ∃ a b, T a y' ∧ T b z' ∧ Projective.exponent Q e x a b
```

### [gp_logic_exponent](ReturnSubplaneLogic.lean#L119)

Theorem

```lean
theorem gp_logic_exponent :
    ir_carry (gp_grid Q e f R E F T) (Projective.exponent Q e) (Projective.exponent R E)
```

### [gp_logic_either](ReturnSubplaneLogic.lean#L134)

Theorem

```lean
theorem gp_logic_either :
    ir_carry (gp_grid Q e f R E F T) (Projective.either Q e) (Projective.either R E)
```

### [gp_logic](ReturnSubplaneLogic.lean#L155)

Theorem

```lean
theorem gp_logic : ir_carry_ops (gp_grid Q e f R E F T) Q R e E
```

## ReturnSubplaneClosure

### [gp_closed](ReturnSubplaneClosure.lean#L49)

Definition

```lean
def gp_closed (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  U e ∧
  (∀ {a b c}, U a → U b → Plus Q e f a b c → U c) ∧
  (∀ {a b}, U a → Plus Q e f a b o → U b) ∧
  (∀ {a b c}, U a → U b → Times Q e f a b c → U c) ∧
  (∀ {a b}, U a → Times Q e f a b e → U b) ∧
  (∀ {a b}, U a → Times Q e f b b a → U b) ∧
  ∀ {a b z}, U a → U b → Grid Q e f a b z → U z
```

### [gp_negated](ReturnSubplaneClosure.lean#L58)

Theorem

```lean
theorem gp_negated (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Plus R E F x' y' O) : ∃ y, T y y'
```

### [gp_inverted](ReturnSubplaneClosure.lean#L67)

Theorem

```lean
theorem gp_inverted (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Times R E F x' y' E) : ∃ y, T y y'
```

### [gp_roots](ReturnSubplaneClosure.lean#L79)

Theorem

```lean
theorem gp_roots (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Times R E F y' y' x') : ∃ y, T y y'
```

### [gp_grid_closed](ReturnSubplaneClosure.lean#L88)

Theorem

```lean
theorem gp_grid_closed (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) :
    gp_closed R E F O (fun y => ∃ x, gp_grid Q e f R E F T x y)
```

## ReturnSubplaneFrame

### [gp_frame_native](ReturnSubplaneFrame.lean#L48)

Theorem

```lean
theorem gp_frame_native (h : rf_solution Q e K L) :
    Agree (ReadQ K) (Projective.quadrance (Links K) e true) ∧
    Agree (ReadS K) (Projective.spread (Links K) e true) ∧
    Agree (ReadQ L) (Projective.quadrance (Links K) e true) ∧
    Agree (ReadS L) (Projective.spread (Links K) e true)
```

### [gp_frame](ReturnSubplaneFrame.lean#L70)

Theorem

```lean
theorem gp_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    ∃ G, Bridge (Links K) R G ∧ G e E ∧ ir_carry G K (Dual R E true) ∧
      ir_carry G L (Dual R E false) ∧ ir_carry_ops G (Links K) R e E ∧
      ∀ sign, ir_carry G (Projective.quadrance (Links K) e sign) (Projective.quadrance R E sign) ∧
        ir_carry G (Projective.spread (Links K) e sign) (Projective.spread R E sign)
```

### [gp_frame_readings](ReturnSubplaneFrame.lean#L87)

Theorem

```lean
theorem gp_frame_readings (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    ∃ G, Bridge (Links K) R G ∧ G e E ∧ ir_carry G K (Dual R E true) ∧
      ir_carry G L (Dual R E false) ∧ ir_carry_ops G (Links K) R e E ∧
      (∀ sign, ir_carry G (Projective.quadrance (Links K) e sign) (Projective.quadrance R E sign) ∧
        ir_carry G (Projective.spread (Links K) e sign) (Projective.spread R E sign)) ∧
      ir_carry G (ReadQ K) (Projective.quadrance R E true) ∧
      ir_carry G (ReadS K) (Projective.spread R E true)
```

## ReturnSubplaneComposition

### [gp_through](ReturnSubplaneComposition.lean#L50)

Definition

```lean
def gp_through (G : X → Z → Prop) (H : Y → Z → Prop) (x : X) (y : Y) :=
  ∃ z, G x z ∧ H y z
```

### [gp_transfer](ReturnSubplaneComposition.lean#L53)

Theorem

```lean
theorem gp_transfer (a : ir_carry G K B') (b : ir_carry H C B') :
    ir_carry (gp_through G H) K C
```

### [gp_algebra](ReturnSubplaneComposition.lean#L58)

Theorem

```lean
theorem gp_algebra (a : ir_carry_ops G Q P e i') (b : ir_carry_ops H R P E i') :
    ir_carry_ops (gp_through G H) Q R e E
```

### [gp_cover](ReturnSubplaneComposition.lean#L67)

Theorem

```lean
theorem gp_cover (a : ∀ x, ∃ z, G x z) (b : ∀ z, ∃ y, H y z) :
    ∀ x, ∃ y, gp_through G H x y
```

### [gp_through_image](ReturnSubplaneComposition.lean#L74)

Theorem

```lean
theorem gp_through_image (a : ∀ y, ∃ z, H y z) (b : ∀ z, ∃ x, G x z) :
    ∀ y, ∃ x, gp_through G H x y
```

## ReturnSubplaneCopy

### [gp_copy](ReturnSubplaneCopy.lean#L52)

Definition

```lean
def gp_copy (Q : X → X → Prop) (e : X) (C D : Y → Y → Y → Prop)
    (E : Y) (T : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, T x y) ∧ T e E ∧
  (∀ {x y i j}, T x i → T y j → (Q x y ↔ Links C i j)) ∧
  ir_carry T (Dual Q e true) C ∧ ir_carry T (Dual Q e false) D ∧
  ir_carry_ops T Q (Links C) e E ∧
  (∀ b, ir_carry T (Projective.quadrance Q e b) (Projective.quadrance (Links C) E b) ∧
    ir_carry T (Projective.spread Q e b) (Projective.spread (Links C) E b)) ∧
  ir_carry T (Projective.quadrance Q e true) (ReadQ C) ∧
  ir_carry T (Projective.spread Q e true) (ReadS C) ∧
  (∀ {x y i j}, T x i → T y j → ∀ w, C i j w ↔ ∃ z, Dual Q e true x y z ∧ T z w) ∧
  (∀ {x y i j}, T x i → T y j → ∀ w, D i j w ↔ ∃ z, Dual Q e false x y z ∧ T z w)
```

### [gp_complete](ReturnSubplaneCopy.lean#L68)

Theorem

```lean
theorem gp_complete (s : Start Q e f o) (t : Start P i' j' o')
    (m : gp_axis Q e f P i' j' G) (sign : Bool)
    (d : ∀ y, ∃ z, H y z) (c : ir_carry H C (Dual P i' sign)) :
    let W := gp_through (gp_grid Q e f P i' j' G) H
    ∀ {x y i j}, W x i → W y j → ∀ w, C i j w ↔ ∃ z, Dual Q e sign x y z ∧ W z w
```

### [gp_present](ReturnSubplaneCopy.lean#L86)

Theorem

```lean
theorem gp_present (s : Start Q e f o) (k : rf_solution R E C D')
    (v : cx_frame C E P i' j' o') (m : gp_axis Q e f P i' j' G) :
    ∃ H, Bridge (Links C) P H ∧ H E i' ∧
      gp_copy Q e C D' E (gp_through (gp_grid Q e f P i' j' G) H)
```

## ReturnSubplaneImage

### [gp_complex](ReturnSubplaneImage.lean#L49)

Definition

```lean
def gp_complex (Q : X → X → Prop) (e f o i x : X) : Prop :=
  ∃ a b, Cartesian Q e f i x a b ∧ cb_constructible Q e f o a ∧ cb_constructible Q e f o b
```

### [gp_point](ReturnSubplaneImage.lean#L53)

Definition

```lean
def gp_point (Q : X → X → Prop) (e f o i x : X) : Prop :=
  ∃ a b, Grid Q e f a b x ∧ gp_complex Q e f o i a ∧ gp_complex Q e f o i b
```

### [gp_oriented](ReturnSubplaneImage.lean#L56)

Theorem

```lean
theorem gp_oriented (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I) :
    ∃ T, gp_axis Q e f R E F T ∧ T i I ∧
      ∀ W, gp_axis Q e f R E F W → W i I → ∀ x y, W x y ↔ T x y
```

### [gp_exists](ReturnSubplaneImage.lean#L66)

Theorem

```lean
theorem gp_exists (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o) :
    ∃ T, gp_axis Q e f R E F T
```

### [gp_fixed_image](ReturnSubplaneImage.lean#L74)

Theorem

```lean
theorem gp_fixed_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (v : Adjoint R E F y' y') :
    (∃ x, T x y') ↔ cb_constructible R E F O y'
```

### [gp_scalar_image](ReturnSubplaneImage.lean#L84)

Theorem

```lean
theorem gp_scalar_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (pk : AxialPhase R E F O I) (y : Y) :
    (∃ x, T x y) ↔ gp_complex R E F O I y
```

### [gp_image](ReturnSubplaneImage.lean#L94)

Theorem

```lean
theorem gp_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (pk : AxialPhase R E F O I) (y : Y) :
    (∃ x, gp_grid Q e f R E F T x y) ↔ gp_point R E F O I y
```

### [gp_onto_iff](ReturnSubplaneImage.lean#L109)

Theorem

```lean
theorem gp_onto_iff (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) :
    (∀ y, ∃ x, gp_grid Q e f R E F T x y) ↔ ge_exhaustive R E F O
```

## ReturnSubplaneLeast

### [gp_marks](ReturnSubplaneLeast.lean#L48)

Theorem

```lean
theorem gp_marks (s : Start Q e f o) (ph : AxialPhase Q e f o i) (u : gp_closed Q e f o U) :
    U o ∧ U i
```

### [gp_least](ReturnSubplaneLeast.lean#L58)

Theorem

```lean
theorem gp_least (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (u : gp_closed Q e f o U) (a : gp_point Q e f o i x) : U x
```

### [gp_minimal](ReturnSubplaneLeast.lean#L74)

Theorem

```lean
theorem gp_minimal (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o) (m : gp_axis Q e f R E F T) (y : Y) :
    (∃ x, gp_grid Q e f R E F T x y) ↔
      ∀ U, gp_closed R E F O U → U y
```

### [gp_intrinsic](ReturnSubplaneLeast.lean#L82)

Theorem

```lean
theorem gp_intrinsic (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (x : X) : gp_point Q e f o i x ↔ ∀ U, gp_closed Q e f o U → U x
```

## ReturnSubplaneFeedback

### [gp_outputs](ReturnSubplaneFeedback.lean#L50)

Definition

```lean
def gp_outputs (Q : X → X → Prop) (e : X) (U : X → Prop) : Prop :=
  ∀ {x y}, U x → U y → ∀ (sign : Bool) (z : X),
    Dual Q e sign x y z ∨ Projective.quadrance Q e sign x y z ∨
      Projective.spread Q e sign x y z → U z
```

### [gp_grid_outputs](ReturnSubplaneFeedback.lean#L55)

Theorem

```lean
theorem gp_grid_outputs (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) :
    gp_outputs R E (fun y => ∃ x, gp_grid Q e f R E F T x y)
```

### [gp_stable](ReturnSubplaneFeedback.lean#L70)

Theorem

```lean
theorem gp_stable (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ U, gp_closed Q e f o U ∧ gp_outputs Q e U ∧
      (∀ x, U x ↔ ∀ V, gp_closed Q e f o V → V x) ∧
      (∀ x, Adjoint Q e f x x → (U x ↔ cb_constructible Q e f o x))
```

### [gp_feedback](ReturnSubplaneFeedback.lean#L87)

Theorem

```lean
theorem gp_feedback (h : rf_law Q e o) (s : Start Q e f o) (x : X) :
    (∀ U, gp_closed Q e f o U → U x) ↔
      (∀ U, gp_closed Q e f o U → gp_outputs Q e U → U x)
```

## ReturnSubplaneUniversal

### [gp_into](ReturnSubplaneUniversal.lean#L52)

Theorem

```lean
theorem gp_into (h : rf_law Q e o) (s : Start Q e f o) (a : ge_exhaustive Q e f o)
    (k : rf_solution R E C D') :
    ∃ T, gp_copy Q e C D' E T ∧
      ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
        ((∀ y, ∃ x, T x y) ↔ ge_exhaustive P i j u)
```

### [gp_universal](ReturnSubplaneUniversal.lean#L72)

Theorem

```lean
theorem gp_universal :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o ∧ Start Q e f o ∧ ge_exhaustive Q e f o ∧
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧ ¬ cb_cube Q e f ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∃ T, gp_copy Q e C D E T ∧
          ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
            ((∀ y, ∃ x, T x y) ↔ ge_exhaustive P i j u)
```

## ReturnSubplaneGap

### [gp_double](ReturnSubplaneGap.lean#L48)

Theorem

```lean
theorem gp_double (s : Start Q e f o) (t : Start R E F O)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (v : Plus R E F E E d') : ∃ d, Plus Q e f e e d ∧ T d d'
```

### [gp_omit](ReturnSubplaneGap.lean#L63)

Theorem

```lean
theorem gp_omit (s : Start Q e f o) (t : Start R E F O) (no : ¬ cb_cube Q e f)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (mul : ir_carry T (Projective.times Q e) (Projective.times R E))
    (sq : Times R E F x' x' y') (cu : Times R E F y' x' d') (v : Plus R E F E E d') :
    ¬ ∃ x, T x x'
```

### [gp_mixed](ReturnSubplaneGap.lean#L84)

Theorem

```lean
theorem gp_mixed (h : rf_law Q e o) (s : Start Q e f o) (t : Start (Links C) E F O)
    (no : ¬ cb_cube Q e f) (m : gp_copy Q e C D' E T)
    (v : Plus (Links C) E F E E d') (hit : C x' y' d') :
    (∃ x, T x x') → ¬ ∃ y, T y y'
```

## ReturnSubplaneStrict

### [gp_strict](ReturnSubplaneStrict.lean#L51)

Theorem

```lean
theorem gp_strict :
    ∃ (X Y : Type) (Q : X → X → Prop) (e f o : X) (C D : Y → Y → Y → Prop)
      (E F O r d : Y) (A : Nat → Y → Prop) (U : Y → Prop),
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧ Start Q e f o ∧
      ge_exhaustive Q e f o ∧ cu_history C D E F O A ∧
      (∃ T, gp_copy Q e C D E T) ∧
      gp_closed (Links C) E F O U ∧ gp_outputs (Links C) E U ∧
      (∀ y, U y ↔ ∀ V, gp_closed (Links C) E F O V → V y) ∧
      Plus (Links C) E F E E d ∧ U d ∧
      Adjoint (Links C) E F r r ∧ (∃ b, Times (Links C) E F r r b ∧ Times (Links C) E F b r d) ∧
      (¬ U r) ∧ (∃ n, ∀ m, n ≤ m → A m r) ∧
      ∃ n i j, A n i ∧ A n j ∧ A n d ∧ C i j d ∧
        ∀ T, gp_copy Q e C D E T →
          (∃ x, T x d) ∧ (¬ ∃ x, T x r) ∧ ((∃ x, T x i) → ¬ ∃ y, T y j)
```

## ReturnSubplaneRecord

### [gp_coverage](ReturnSubplaneRecord.lean#L48)

Theorem

```lean
theorem gp_coverage (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, gp_closed Q e f o U → gp_outputs Q e U → ∀ x, U x) ↔
      ge_exhaustive Q e f o
```

### [gp_selection](ReturnSubplaneRecord.lean#L66)

Theorem

```lean
theorem gp_selection :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∃ T, gp_copy Q e C D E T ∧
          ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
            ((∀ y, ∃ x, T x y) ↔
             ∀ V, gp_closed P i j u V → gp_outputs P i V → ∀ y, V y)
```

### [gp_record](ReturnSubplaneRecord.lean#L82)

Theorem

```lean
theorem gp_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      ((∃ (Z : Type) (P : Z → Z → Prop) (i : Z),
         rf_solution P i (Dual P i true) (Dual P i false) ∧ ∃ T, gp_copy P i K L e T) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
         ∀ x, (∀ U, gp_closed R E F O U → U x) ↔
               (∀ U, gp_closed R E F O U → gp_outputs R E U → U x)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
