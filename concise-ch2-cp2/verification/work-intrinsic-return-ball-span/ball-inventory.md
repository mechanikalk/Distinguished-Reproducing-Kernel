# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [ball-audit.json](ball-audit.json).

## ReturnBallBase

### [bs_half](ReturnBallBase.lean#L47)

Definition

```lean
def bs_half (Q : X → X → Prop) (e f t : X) :=
  ∃ u b, Adjoint Q e f t u ∧ Plus Q e f t u b ∧ NormLess Q e e b
```

### [bs_open](ReturnBallBase.lean#L50)

Definition

```lean
def bs_open (Q : X → X → Prop) (L : X → X → X → Prop) (d : X) :=
  ∃ x y, UnitInterior Q x ∧ UnitInterior Q y ∧ L x y d
```

### [bs_axis](ReturnBallBase.lean#L53)

Definition

```lean
def bs_axis (Q : X → X → Prop) (e : X) (L : X → X → X → Prop) (d : X) :=
  ∃ x y, Radial Q e x ∧ Radial Q e y ∧ UnitInterior Q x ∧ UnitInterior Q y ∧ L x y d
```

### [bs_half_live](ReturnBallBase.lean#L56)

Theorem

```lean
theorem bs_half_live (s : Start Q e f o) (test : bs_half Q e f t) : ¬ Origin Q t
```

### [bs_nonpole](ReturnBallBase.lean#L69)

Theorem

```lean
theorem bs_nonpole (s : Start Q e f o) (inside : UnitInterior Q z)
    (gap : Plus Q e f z a e) : ¬ Origin Q a
```

### [bs_cube](ReturnBallBase.lean#L79)

Theorem

```lean
theorem bs_cube (p : Spine Q e f o) (rt : Radial Q e t) : ∃ d, Cube Q e t d
```

### [bs_inv_cube](ReturnBallBase.lean#L85)

Theorem

```lean
theorem bs_inv_cube (s : Start Q e f o) (inv : Times Q e f a t e)
    (au : Cube Q e a u) (td : Cube Q e t d) : Projective.inverse Q e u d
```

### [bs_cell](ReturnBallBase.lean#L92)

Theorem

```lean
theorem bs_cell (s : Start Q e f o) (pair : Projective.pairing Q e x y z)
    (gap : Plus Q e f z a e) (inv : Times Q e f a t e) (td : Cube Q e t d) :
    Dual Q e false x y d
```

### [bs_read](ReturnBallBase.lean#L100)

Theorem

```lean
theorem bs_read (s : Start Q e f o)
    (inside : ∀ z, Projective.pairing Q e x y z → UnitInterior Q z)
    (cell : Dual Q e false x y d) :
    ∃ z a t, UnitInterior Q z ∧ Plus Q e f z a e ∧ Times Q e f a t e ∧ Cube Q e t d
```

## ReturnBallCauchy

### [bs_cauchy_bound](ReturnBallCauchy.lean#L49)

Theorem

```lean
theorem bs_cauchy_bound (s : Start Q e f o) (iy : UnitInterior Q y)
    (pair : Projective.pairing Q e x y z) :
    ∃ a v, Projective.pairing Q e x x a ∧ Projective.pairing Q e z z v ∧
      NormBelow Q e f v a
```

### [bs_cauchy_inner](ReturnBallCauchy.lean#L67)

Theorem

```lean
theorem bs_cauchy_inner (s : Start Q e f o) (ix : UnitInterior Q x) (iy : UnitInterior Q y)
    (pair : Projective.pairing Q e x y z) : UnitInterior Q z
```

### [bs_cauchy](ReturnBallCauchy.lean#L75)

Theorem

```lean
theorem bs_cauchy (_h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (_r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) (iy : UnitInterior (Links K) y)
    (pair : Projective.pairing (Links K) e x y z) : UnitInterior (Links K) z
```

## ReturnBallFactor

### [bs_factor](ReturnBallFactor.lean#L50)

Theorem

```lean
theorem bs_factor (h : rf_law Q e o) (s : Start Q e f o)
    (rz : Radial Q e z) (inside : UnitInterior Q z) :
    ∃ x y, Radial Q e x ∧ Radial Q e y ∧
      UnitInterior Q x ∧ UnitInterior Q y ∧ Projective.pairing Q e x y z
```

## ReturnBallTrace

### [bs_trace_gap](ReturnBallTrace.lean#L51)

Theorem

```lean
theorem bs_trace_gap (s : Start Q e f o) (ve : Plus Q e f v e t)
    (ad : Adjoint Q e f t u) (vw' : Adjoint Q e f v w)
    (vw : Times Q e f v w j) (tu : Times Q e f t u k)
    (tr : Plus Q e f t u b) : NormLess Q e j k ↔ NormLess Q e e b
```

### [bs_trace_line](ReturnBallTrace.lean#L70)

Theorem

```lean
theorem bs_trace_line (s : Start Q e f o) (zh : Plus Q e f z a e)
    (inv : Times Q e f a t e) (ad : Adjoint Q e f t u) (tr : Plus Q e f t u b) :
    UnitInterior Q z ↔ NormLess Q e e b
```

### [bs_trace](ReturnBallTrace.lean#L94)

Theorem

```lean
theorem bs_trace (_h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (_r : ReturnsAt K e f o) (zh : Plus (Links K) e f z a e)
    (inv : Times (Links K) e f a t e) (ad : Adjoint (Links K) e f t u)
    (tr : Plus (Links K) e f t u b) : UnitInterior (Links K) z ↔ NormLess (Links K) e e b
```

## ReturnBallRange

### [bs_pair_range](ReturnBallRange.lean#L49)

Theorem

```lean
theorem bs_pair_range (h : rf_law Q e o) (s : Start Q e f o) (z : X) :
    (∃ x y, UnitInterior Q x ∧ UnitInterior Q y ∧ Projective.pairing Q e x y z) ↔
      Radial Q e z ∧ UnitInterior Q z
```

### [bs_half_iff](ReturnBallRange.lean#L60)

Theorem

```lean
theorem bs_half_iff (s : Start Q e f o) :
    bs_half Q e f t ↔ ∃ z a, UnitInterior Q z ∧ Plus Q e f z a e ∧ Times Q e f a t e
```

### [bs_forward](ReturnBallRange.lean#L79)

Theorem

```lean
theorem bs_forward (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (d : X) (hit : bs_open Q L d) : ∃ t, bs_half Q e f t ∧ Cube Q e t d
```

### [bs_backward](ReturnBallRange.lean#L85)

Theorem

```lean
theorem bs_backward (h : rf_law Q e o) (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (half : bs_half Q e f t) (td : Cube Q e t d) : bs_axis Q e L d
```

### [bs_weaken](ReturnBallRange.lean#L92)

Theorem

```lean
theorem bs_weaken (a : bs_axis Q e L d) : bs_open Q L d
```

### [bs_range](ReturnBallRange.lean#L97)

Theorem

```lean
theorem bs_range (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) (d : X) :
    (bs_open Q L d ↔ bs_axis Q e L d) ∧
    (bs_open Q L d ↔ ∃ t, bs_half Q e f t ∧ Cube Q e t d)
```

### [bs_no_zero](ReturnBallRange.lean#L106)

Theorem

```lean
theorem bs_no_zero (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (hit : bs_open Q L d) : ¬ Origin Q d
```

## ReturnBallShift

### [bs_trace_shift](ReturnBallShift.lean#L46)

Theorem

```lean
theorem bs_trace_shift (s : Start Q e f o) (tu : Adjoint Q e f t u)
    (sum : Plus Q e f t u d) (fa : Adjoint Q e f a a)
    (ta : Plus Q e f t a v) (da : Plus Q e f d a j)
    (ej : NormBelow Q e f e j) (oa : NormLess Q e o a) : bs_half Q e f v
```

### [bs_next](ReturnBallShift.lean#L60)

Theorem

```lean
theorem bs_next (s : Start Q e f o) (test : bs_half Q e f t)
    (te : Plus Q e f t e v) : bs_half Q e f v
```

### [bs_above](ReturnBallShift.lean#L68)

Theorem

```lean
theorem bs_above (s : Start Q e f o) (ea : NormBelow Q e f e a) : bs_half Q e f a
```

### [bs_shift](ReturnBallShift.lean#L79)

Theorem

```lean
theorem bs_shift (h : rf_law Q e o) (s : Start Q e f o) (rt : Radial Q e t) :
    ∃ a v, Plus Q e f t a v ∧ bs_half Q e f a ∧ bs_half Q e f v
```

## ReturnBallDifference

### [bs_second](ReturnBallDifference.lean#L48)

Definition

```lean
def bs_second (Q : X → X → Prop) (e : X) (U : X → Prop) (x : X) :=
  ∃ i j k l m, U i ∧ U j ∧ U k ∧ Projective.plus Q e i l j ∧ Projective.plus Q e j m k ∧ Projective.plus Q e l x m
```

### [bs_six](ReturnBallDifference.lean#L51)

Definition

```lean
def bs_six (Q : X → X → Prop) (e : X) (U : X → Prop) (x : X) :=
  ∃ a b, bs_second Q e U a ∧ bs_second Q e U b ∧ Projective.plus Q e a x b
```

### [bs_second_sub](ReturnBallDifference.lean#L54)

Theorem

```lean
theorem bs_second_sub (sub : ∀ i j k, U i → U k → Projective.plus Q e i j k → U j)
    {V : X → Prop} (incl : ∀ i, V i → U i) (d : bs_second Q e V x) : U x
```

### [bs_difference](ReturnBallDifference.lean#L60)

Theorem

```lean
theorem bs_difference (s : Start Q e f o)
    (cover : ∀ z, bs_half Q e f z → ∀ y, Cube Q e z y → U y)
    (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (eu : bs_half Q e f u) (ue : Plus Q e f u e t)
    (dt : Times Q e f d t a) (na : Times Q e f n a x) : bs_second Q e U x
```

### [bs_build](ReturnBallDifference.lean#L107)

Theorem

```lean
theorem bs_build (h : rf_law Q e o) (s : Start Q e f o)
    (cover : ∀ z, bs_half Q e f z → ∀ y, Cube Q e z y → U y)
    (rx : Radial Q e x) : bs_six Q e U x
```

## ReturnBallSpan

### [bs_axis_test](ReturnBallSpan.lean#L47)

Theorem

```lean
theorem bs_axis_test (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) (x : X) :
    Radial Q e x ↔ bs_six Q e (bs_axis Q e L) x
```

### [bs_six_sub](ReturnBallSpan.lean#L54)

Theorem

```lean
theorem bs_six_sub {V : X → Prop} (sub : ∀ i j k, U i → U k → Projective.plus Q e i j k → U j)
    (incl : ∀ i, V i → U i) (d : bs_six Q e V x) : U x
```

### [bs_axis_span](ReturnBallSpan.lean#L59)

Theorem

```lean
theorem bs_axis_span (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (cover : ∀ i, bs_axis Q e L i → U i) : ∀ x, Radial Q e x → U x
```

### [bs_move_second](ReturnBallSpan.lean#L66)

Theorem

```lean
theorem bs_move_second (g : Bridge Q R T) (op : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (hit : ∀ x y, T x y → (U x ↔ V y)) (a : T x I) :
    bs_second Q e U x ↔ bs_second R E V I
```

### [bs_move_six](ReturnBallSpan.lean#L74)

Theorem

```lean
theorem bs_move_six (g : Bridge Q R T) (op : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (hit : ∀ x y, T x y → (U x ↔ V y)) (a : T x I) :
    bs_six Q e U x ↔ bs_six R E V I
```

### [bs_move_open](ReturnBallSpan.lean#L80)

Theorem

```lean
theorem bs_move_open (g : Bridge (Links K) R T) (l : ir_carry T L C) (a : T x I) :
    bs_open (Links K) L x ↔ bs_open R C I
```

### [bs_move_axis](ReturnBallSpan.lean#L86)

Theorem

```lean
theorem bs_move_axis (g : Bridge (Links K) R T) (l : ir_carry T L C)
    (ax : ∀ x y, T x y → (Radial (Links K) e x ↔ Radial R E y)) (a : T x I) :
    bs_axis (Links K) e L x ↔ bs_axis R E C I
```

## ReturnBallTotal

### [bs_total](ReturnBallTotal.lean#L47)

Theorem

```lean
theorem bs_total (h : rf_solution Q e K L) (x : X) :
    (bs_open (Links K) L x ↔ bs_axis (Links K) e L x) ∧
    (Radial (Links K) e x ↔ bs_six (Links K) e (bs_axis (Links K) e L) x)
```

### [bs_minimal](ReturnBallTotal.lean#L65)

Theorem

```lean
theorem bs_minimal (h : rf_solution Q e K L)
    (sub : ∀ i j k, U i → U k → Projective.plus (Links K) e i j k → U j)
    (cover : ∀ b, bs_axis (Links K) e L b → U b) : ∀ x, Radial (Links K) e x → U x
```

### [bs_solution_span](ReturnBallTotal.lean#L70)

Theorem

```lean
theorem bs_solution_span (h : rf_solution Q e K L) (x : X) :
    Radial (Links K) e x ↔
    ∀ U : X → Prop, (∀ i j k, U i → U k → Projective.plus (Links K) e i j k → U j) →
      (∀ b, bs_open (Links K) L b → U b) → U x
```

## ReturnBallGrid

### [bs_grid](ReturnBallGrid.lean#L46)

Theorem

```lean
theorem bs_grid (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (hit : ∀ d, bs_axis Q e L d → U d)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (grid : ∀ i j z, U i → U j → Grid Q e f i j z → U z) :
    ∀ x, U x
```

### [bs_subtract](ReturnBallGrid.lean#L56)

Theorem

```lean
theorem bs_subtract (s : Start Q e f o) (c : gp_closed Q e f o U)
    (i j k : X) (ui : U i) (uk : U k) (ij : Plus Q e f i j k) : U j
```

### [bs_onto](ReturnBallGrid.lean#L66)

Theorem

```lean
theorem bs_onto (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (obs : rf_observe R E C D')
    (m : gp_axis Q e f R E F T) :
    (∀ d, bs_axis R E D' d → ∃ x, T x d) ↔
    ∀ y, ∃ x, gp_grid Q e f R E F T x y
```

### [bs_onto_inputs](ReturnBallGrid.lean#L83)

Theorem

```lean
theorem bs_onto_inputs (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    (∀ d, Radial R E d → UnitInterior R d → ∃ x, T x d) ↔
    ∀ y, ∃ x, gp_grid Q e f R E F T x y
```

## ReturnBallBranches

### [bs_branch_sum](ReturnBallBranches.lean#L50)

Theorem

```lean
theorem bs_branch_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (ne : x ≠ y) (sum : Plus Q e f x y b) (xx : Times Q e f x x a)
    (ax : Times Q e f a x d) (yy : Times Q e f y y c) (cy : Times Q e f c y d) :
    ∃ w, Cube Q e b w ∧ Plus Q e f d w o
```

### [bs_real_branches](ReturnBallBranches.lean#L91)

Theorem

```lean
theorem bs_real_branches (h : rf_law Q e o) (s : Start Q e f o) (td : Cube Q e t d)
    (fd : Adjoint Q e f d d) (half : bs_half Q e f t) :
    (Adjoint Q e f t t ∧ NormLess Q e o t) ∨
      ∃ b w, NormLess Q e e b ∧ Cube Q e b w ∧ Plus Q e f d w o
```

## ReturnBallRotation

### [bs_rot_unit](ReturnBallRotation.lean#L50)

Theorem

```lean
theorem bs_rot_unit (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ c j, Adjoint Q e f c j ∧ Plus Q e f c j e ∧ Times Q e f c j e
```

### [bs_rot_cube](ReturnBallRotation.lean#L73)

Theorem

```lean
theorem bs_rot_cube (p : Spine Q e f o) (tr : Plus Q e f c j e)
    (cj : Times Q e f c j e) : ∃ q, Cube Q e c q ∧ Plus Q e f q e o
```

### [bs_rotate](ReturnBallRotation.lean#L89)

Theorem

```lean
theorem bs_rotate (h : rf_law Q e o) (s : Start Q e f o) (eb : NormLess Q e e b)
    (bw : Cube Q e b w) (neg : Plus Q e f d w o) :
    ∃ t, bs_half Q e f t ∧ Cube Q e t d
```

## ReturnBallPositive

### [bs_pos_order](ReturnBallPositive.lean#L48)

Theorem

```lean
theorem bs_pos_order (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (oy : NormBelow Q e f o y)
    (xb : Cube Q e x b) (yv : Cube Q e y v) :
    NormLess Q e b v ↔ NormLess Q e x y
```

### [bs_pos_half](ReturnBallPositive.lean#L74)

Theorem

```lean
theorem bs_pos_half (h : rf_law Q e o) (s : Start Q e f o)
    (oy : NormBelow Q e f o y) (ot : NormBelow Q e f o t) (half : Plus Q e f y y e) :
    bs_half Q e f t ↔ NormLess Q e y t
```

### [bs_pos_real](ReturnBallPositive.lean#L94)

Theorem

```lean
theorem bs_pos_real (h : rf_law Q e o) (s : Start Q e f o)
    (od : NormBelow Q e f o d) (td : Cube Q e t d) (half : bs_half Q e f t) :
    NormBelow Q e f o t
```

### [bs_eighth](ReturnBallPositive.lean#L114)

Theorem

```lean
theorem bs_eighth (s : Start Q e f o) :
    ∃ y z, NormBelow Q e f o y ∧ Plus Q e f y y e ∧ Cube Q e y z
```

### [bs_positive](ReturnBallPositive.lean#L128)

Theorem

```lean
theorem bs_positive (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (od : NormBelow Q e f o d) (oy : NormBelow Q e f o y) (half : Plus Q e f y y e)
    (edge : Cube Q e y z) :
    bs_open Q L d ↔ NormLess Q e z d ∧ (∃ t, Cube Q e t d)
```

## ReturnBallNegative

### [bs_neg_unit](ReturnBallNegative.lean#L52)

Theorem

```lean
theorem bs_neg_unit (h : rf_law Q e o) (s : Start Q e f o) (ob : NormBelow Q e f o b)
    (bw : Cube Q e b w) : NormLess Q e e b ↔ NormLess Q e e w
```

### [bs_negative](ReturnBallNegative.lean#L75)

Theorem

```lean
theorem bs_negative (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (ow : NormBelow Q e f o w) (neg : Plus Q e f d w o) :
    bs_open Q L d ↔ NormLess Q e e w ∧ (∃ t, Cube Q e t w)
```

## ReturnBallSigns

### [bs_cube_read](ReturnBallSigns.lean#L47)

Theorem

```lean
theorem bs_cube_read (s : Start Q e f o) (d : X) :
    (∃ t, Cube Q e t d) ↔ ∃ t a, Times Q e f t t a ∧ Times Q e f a t d
```

### [bs_signs](ReturnBallSigns.lean#L59)

Theorem

```lean
theorem bs_signs (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (ew : NormLess (Links K) e e w) (neg : Plus (Links K) e f d w o) :
    (bs_open (Links K) L w ↔ ∃ x, K x x w) ∧
    (bs_open (Links K) L d ↔ bs_open (Links K) L w) ∧
    (∀ x, UnitInterior (Links K) x → ¬ L x x d)
```

### [bs_two](ReturnBallSigns.lean#L88)

Theorem

```lean
theorem bs_two (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e w) :
    ∃ d, Plus (Links K) e f d w o ∧
      (bs_axis (Links K) e L w ↔ cb_target K e) ∧
      (bs_axis (Links K) e L d ↔ cb_target K e) ∧
      (∀ x, UnitInterior (Links K) x → ¬ L x x d)
```

## ReturnBallRecover

### [bs_recover](ReturnBallRecover.lean#L48)

Theorem

```lean
theorem bs_recover (s : Start Q e f o) (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (xx : Times Q e f x x a) (ax : Times Q e f a x d) (xe : Plus Q e f x e u)
    (uv : Cube Q e u v) (vx : Times Q e f v x b) : Plus Q e f v n b
```

## ReturnBallPull

### [bs_pull](ReturnBallPull.lean#L50)

Theorem

```lean
theorem bs_pull {n' : Y} (s : Start Q e f o) (t : Start R E F O)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (mul : ir_carry T (Projective.times Q e) (Projective.times R E))
    (two : Plus R E F E E d') (three : Plus R E F d' E n')
    (nv : ¬ Origin R v') (vx : Times R E F v' x' b')
    (sum : Plus R E F v' n' b') (hit : ∃ y, T y v') : ∃ x, T x x'
```

## ReturnBallNew

### [bs_new_value](ReturnBallNew.lean#L49)

Theorem

```lean
theorem bs_new_value (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) (hit : cb_target K e) :
    ∃ x a u v n b, NormBelow (Links K) e f o x ∧
      Times (Links K) e f x x a ∧ Times (Links K) e f a x d ∧
      Plus (Links K) e f x e u ∧ Cube (Links K) e u v ∧
      Plus (Links K) e f d e n ∧ Times (Links K) e f v x b ∧ Plus (Links K) e f v n b ∧
      ¬ Origin (Links K) v ∧ (∃ y, K y y v) ∧
      (∃ z, UnitInterior (Links K) z ∧ L z z v)
```

## ReturnBallPair

### [bs_pair](ReturnBallPair.lean#L50)

Theorem

```lean
theorem bs_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d m : X) (E F O b n : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G : X → Y → Prop) (x a u v : Y),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      gp_copy (Links K) e C D E G ∧ G d b ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      Plus (Links K) e f m d o ∧ Plus (Links C) E F n b O ∧
      ¬ bs_open (Links K) L d ∧ ¬ bs_open (Links K) L m ∧
      bs_axis (Links C) E D b ∧ bs_axis (Links C) E D n ∧
      (∀ y, UnitInterior (Links C) y → ¬ D y y n) ∧
      NormBelow (Links C) E F O x ∧ Times (Links C) E F x x a ∧ Times (Links C) E F a x b ∧
      Plus (Links C) E F x E u ∧ Cube (Links C) E u v ∧
      (∃ y, C y y v) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y v) ∧
      ¬ (∃ z, G z x) ∧ ¬ (∃ z, G z v)
```

## ReturnBallSkew

### [bs_skew](ReturnBallSkew.lean#L49)

Theorem

```lean
theorem bs_skew (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) :
    ∃ x y u v, Radial Q e x ∧ Radial Q e y ∧
      UnitInterior Q x ∧ UnitInterior Q y ∧ L x y u ∧ L y x v ∧ u ≠ v ∧
      Adjoint Q e f u v ∧ ∃ a i j, Adjoint Q e f a a ∧ Adjoint Q e f i j ∧
        Plus Q e f i j o ∧ ¬ Origin Q i ∧ Plus Q e f a i u ∧ Plus Q e f a j v
```

## ReturnBallReversal

### [bs_reversal](ReturnBallReversal.lean#L49)

Theorem

```lean
theorem bs_reversal (h : rf_solution Q e K L) :
    ∃ x y d, Radial (Links K) e x ∧ Radial (Links K) e y ∧
      UnitInterior (Links K) x ∧ UnitInterior (Links K) y ∧ L x y d ∧ ¬ L y x d
```

### [bs_solution_no_pole](ReturnBallReversal.lean#L71)

Theorem

```lean
theorem bs_solution_no_pole (h : rf_solution Q e K L) (hit : bs_open (Links K) L x) :
    ¬ Origin (Links K) x
```

## ReturnBallRecord

### [bs_frame_range](ReturnBallRecord.lean#L48)

Theorem

```lean
theorem bs_frame_range (u : cx_frame K e R E F O) :
    ∃ y z, NormBelow R E F O y ∧ Plus R E F y y E ∧ Cube R E y z ∧
      (∀ d, bs_open R (Dual R E false) d ↔ ∃ t, bs_half R E F t ∧ Cube R E t d) ∧
      (∀ d, NormBelow R E F O d →
        (bs_open R (Dual R E false) d ↔ NormLess R E z d ∧ ∃ t, Cube R E t d)) ∧
      (∀ d w, NormBelow R E F O w → Plus R E F d w O →
        (bs_open R (Dual R E false) d ↔ NormLess R E E w ∧ ∃ t, Cube R E t w))
```

### [bs_record](ReturnBallRecord.lean#L66)

Theorem

```lean
theorem bs_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ x, (bs_open (Links K) L x ↔ bs_axis (Links K) e L x) ∧
        (Radial (Links K) e x ↔ bs_six (Links K) e (bs_axis (Links K) e L) x)) ∧
      (∀ x, bs_open (Links K) L x → ¬ Origin (Links K) x) ∧
      (∃ x y d, Radial (Links K) e x ∧ Radial (Links K) e y ∧
        UnitInterior (Links K) x ∧ UnitInterior (Links K) y ∧ L x y d ∧ ¬ L y x d) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        ∃ y z, NormBelow R E F O y ∧ Plus R E F y y E ∧ Cube R E y z ∧
          (∀ d, bs_open R (Dual R E false) d ↔ ∃ t, bs_half R E F t ∧ Cube R E t d) ∧
          (∀ d, NormBelow R E F O d →
            (bs_open R (Dual R E false) d ↔ NormLess R E z d ∧ ∃ t, Cube R E t d)) ∧
          (∀ d w, NormBelow R E F O w → Plus R E F d w O →
            (bs_open R (Dual R E false) d ↔ NormLess R E E w ∧ ∃ t, Cube R E t w))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
