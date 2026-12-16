# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [cubic-gap-audit.json](cubic-gap-audit.json).

## ReturnCubicGapBase

### [cb_missing](ReturnCubicGapBase.lean#L12)

Definition

```lean
def cb_missing (F : Type) [Base F] : Prop :=
  ∀ x : F, x * x * x ≠ (Base.one + Base.one)
```

## ReturnCubicGapRational

### [cb_parity](ReturnCubicGapRational.lean#L14)

Theorem

```lean
theorem cb_parity (a : Nat) : (∃ k, a = 2*k) ∨ (∃ k, a = (2*k).succ)
```

### [cb_odd_mul](ReturnCubicGapRational.lean#L26)

Theorem

```lean
theorem cb_odd_mul {a b : Nat} (ha : ∃ u, a = (2*u).succ) (hb : ∃ v, b = (2*v).succ) :
    ∃ k, a*b = (2*k).succ
```

### [cb_odd_ne_even](ReturnCubicGapRational.lean#L33)

Theorem

```lean
theorem cb_odd_ne_even (a b : Nat) : (2*a).succ ≠ 2*b
```

### [cb_even_cube](ReturnCubicGapRational.lean#L44)

Theorem

```lean
theorem cb_even_cube {a b : Nat} (h : a*a*a = 2*b) : ∃ k, a = 2*k
```

### [cb_double_cube](ReturnCubicGapRational.lean#L51)

Theorem

```lean
theorem cb_double_cube (a : Nat) : 2*a*(2*a)*(2*a) = 2*(2*(2*(a*a*a)))
```

### [cb_cancel](ReturnCubicGapRational.lean#L55)

Theorem

```lean
theorem cb_cancel {a b : Nat} (h : 2*a = 2*b) : a = b
```

### [cb_descent](ReturnCubicGapRational.lean#L59)

Theorem

```lean
theorem cb_descent (n : Nat) : ∀ a b : Nat, b ≤ n → 0 < b → a*a*a ≠ 2*(b*b*b)
```

### [cb_times](ReturnCubicGapRational.lean#L82)

Theorem

```lean
theorem cb_times (a d b c e : Nat) (hd : 0 < d) (he : 0 < e) :
    frac a 0 d hd * frac b c e he = frac (a*b) (a*c) (d*e) (Nat.mul_pos hd he)
```

### [cb_two](ReturnCubicGapRational.lean#L95)

Theorem

```lean
theorem cb_two : (Base.one + Base.one : Rational.Q) = frac 2 0 1 Nat.zero_lt_one
```

### [cb_rational](ReturnCubicGapRational.lean#L99)

Theorem

```lean
theorem cb_rational : cb_missing Rational.Q
```

## ReturnCubicGapTower

### [cb_injective](ReturnCubicGapTower.lean#L13)

Theorem

```lean
theorem cb_injective {a b : F} (e : a*a*a = b*b*b) : a = b
```

### [cb_reflect](ReturnCubicGapTower.lean#L28)

Definition

```lean
def cb_reflect (i : Emb F G) : Prop :=
  ∀ (x : G) (a : F), x*x*x = i.send a → ∃ y : F, y*y*y = a ∧ i.send y = x
```

### [cb_extension](ReturnCubicGapTower.lean#L32)

Theorem

```lean
theorem cb_extension (s : Total F) (D : Rad F) : cb_reflect (emb s D)
```

### [cb_comp](ReturnCubicGapTower.lean#L56)

Theorem

```lean
theorem cb_comp {i : Emb F G} {j : Emb G H} (h : cb_reflect i) (k : cb_reflect j) :
    cb_reflect (combineEmb i j)
```

### [cb_insert](ReturnCubicGapTower.lean#L63)

Theorem

```lean
theorem cb_insert (A : Floor) (x : A.L.F) : cb_reflect (insertRoot A x).map
```

### [cb_both](ReturnCubicGapTower.lean#L74)

Theorem

```lean
theorem cb_both (A : Floor) (x : A.L.F) : cb_reflect (both A x).map
```

### [cb_step](ReturnCubicGapTower.lean#L77)

Theorem

```lean
theorem cb_step (n : Nat) : cb_reflect (series.emb n)
```

### [cb_finite](ReturnCubicGapTower.lean#L82)

Theorem

```lean
theorem cb_finite (n m : Nat) (a : series.At n) (x : series.At (n+m))
    (e : series.atStage (n+m) (x*x*x) = series.atStage n a) :
    ∃ y : series.At n, y*y*y = a ∧ series.atStage n y = series.atStage (n+m) x
```

### [cb_descend](ReturnCubicGapTower.lean#L103)

Theorem

```lean
theorem cb_descend (n : Nat) (a : series.At n) (x : Euclid.Line)
    (e : x*x*x = series.atStage n a) :
    ∃ y : series.At n, y*y*y = a ∧ series.atStage n y = x
```

### [cb_series](ReturnCubicGapTower.lean#L115)

Theorem

```lean
theorem cb_series (h : cb_missing Rational.Q) :
    ∀ x : Euclid.Line, x*x*x ≠ Concise.ClaudeModel.Fld.one + Concise.ClaudeModel.Fld.one
```

## ReturnCubicGapComplex

### [cb_complex_descent](ReturnCubicGapComplex.lean#L14)

Theorem

```lean
theorem cb_complex_descent {F : Type} [Fld F] (x : Cplx F) (t : F)
    (eq : Cplx.times (Cplx.times x x) x = Cplx.ofReal t) : ∃ y : F, y*y*y = t
```

### [cb_complex](ReturnCubicGapComplex.lean#L33)

Theorem

```lean
theorem cb_complex (miss : ∀ x : Euclid.Line, x*x*x ≠ Fld.one + Fld.one)
    (x : Euclid.Complex) : x*x*x ≠ Fld.one + Fld.one
```

## ReturnCubicGapAgreement

### [cb_constructible](ReturnCubicGapAgreement.lean#L49)

Definition

```lean
def cb_constructible (Q : X → X → Prop) (e f o x : X) : Prop :=
  ∀ U : X → Prop, U o → U e →
    (∀ {a b c}, U a → U b → Plus Q e f a b c → U c) →
    (∀ {a b}, U a → Plus Q e f a b o → U b) →
    (∀ {a b c}, U a → U b → Times Q e f a b c → U c) →
    (∀ {a b}, U a → Times Q e f a b e → U b) →
    (∀ {a b}, U a → SquareValue Q e f b → Times Q e f b b a → U b) → U x
```

### [cb_zero](ReturnCubicGapAgreement.lean#L57)

Theorem

```lean
theorem cb_zero : cb_constructible Q e f o o
```

### [cb_one](ReturnCubicGapAgreement.lean#L60)

Theorem

```lean
theorem cb_one : cb_constructible Q e f o e
```

### [cb_add](ReturnCubicGapAgreement.lean#L63)

Theorem

```lean
theorem cb_add (ha : cb_constructible Q e f o a) (hb : cb_constructible Q e f o b)
    (k : Plus Q e f a b c) : cb_constructible Q e f o c
```

### [cb_neg](ReturnCubicGapAgreement.lean#L67)

Theorem

```lean
theorem cb_neg (ha : cb_constructible Q e f o a) (k : Plus Q e f a b o) :
    cb_constructible Q e f o b
```

### [cb_mul](ReturnCubicGapAgreement.lean#L71)

Theorem

```lean
theorem cb_mul (ha : cb_constructible Q e f o a) (hb : cb_constructible Q e f o b)
    (k : Times Q e f a b c) : cb_constructible Q e f o c
```

### [cb_inv](ReturnCubicGapAgreement.lean#L75)

Theorem

```lean
theorem cb_inv (ha : cb_constructible Q e f o a) (k : Times Q e f a b e) :
    cb_constructible Q e f o b
```

### [cb_root](ReturnCubicGapAgreement.lean#L79)

Theorem

```lean
theorem cb_root (ha : cb_constructible Q e f o a) (sb : SquareValue Q e f b)
    (k : Times Q e f b b a) : cb_constructible Q e f o b
```

### [cb_positive](ReturnCubicGapAgreement.lean#L85)

Theorem

```lean
theorem cb_positive (h : rf_law Q e o) (s : Start Q e f o)
    (m : cx_fixed Q e f R E F T) (xa : T x I) (sx : SquareValue Q e f x) :
    SquareValue R E F I
```

### [cb_positive_iff](ReturnCubicGapAgreement.lean#L93)

Theorem

```lean
theorem cb_positive_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xa : T x I) :
    SquareValue Q e f x ↔ SquareValue R E F I
```

### [cb_sign](ReturnCubicGapAgreement.lean#L101)

Theorem

```lean
theorem cb_sign (h : rf_law Q e o) (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ∨ ∃ b, Plus Q e f x b o ∧ SquareValue Q e f b
```

### [cb_comparison](ReturnCubicGapAgreement.lean#L107)

Theorem

```lean
theorem cb_comparison (h : rf_law Q e o) (s : Start Q e f o) :
    NormComparison Q e f
```

### [cb_real_root](ReturnCubicGapAgreement.lean#L113)

Theorem

```lean
theorem cb_real_root (h : rf_law Q e o) (s : Start Q e f o)
    (ha : cb_constructible Q e f o a) (fb : Adjoint Q e f b b)
    (bb : Times Q e f b b a) : cb_constructible Q e f o b
```

### [cb_order](ReturnCubicGapAgreement.lean#L123)

Theorem

```lean
theorem cb_order (h : rf_law Q e o) (s : Start Q e f o)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (yj : T y J) (le : NormBelow Q e f x y) :
    NormBelow R E F I J
```

### [cb_order_iff](ReturnCubicGapAgreement.lean#L130)

Theorem

```lean
theorem cb_order_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (yj : T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J
```

### [cb_real](ReturnCubicGapAgreement.lean#L137)

Theorem

```lean
theorem cb_real (s : Start Q e f o) (hx : cb_constructible Q e f o x) :
    Adjoint Q e f x x
```

### [cb_shared](ReturnCubicGapAgreement.lean#L150)

Theorem

```lean
theorem cb_shared (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) :
    ∃ y, T x y ∧ S x y ∧ cb_constructible R E F O y
```

### [cb_agreement](ReturnCubicGapAgreement.lean#L202)

Theorem

```lean
theorem cb_agreement (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) (xi : T x I) (xj : S x J) : I=J
```

### [cb_agreement_iff](ReturnCubicGapAgreement.lean#L209)

Theorem

```lean
theorem cb_agreement_iff (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) : T x I ↔ S x I
```

### [cb_transport](ReturnCubicGapAgreement.lean#L216)

Theorem

```lean
theorem cb_transport (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (hx : cb_constructible Q e f o x) :
    cb_constructible R E F O I
```

### [cb_transport_iff](ReturnCubicGapAgreement.lean#L222)

Theorem

```lean
theorem cb_transport_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) :
    cb_constructible Q e f o x ↔ cb_constructible R E F O I
```

## ReturnCubicGapImage

### [cb_target](ReturnCubicGapImage.lean#L45)

Definition

```lean
def cb_target (K : X → X → X → Prop) (e : X) : Prop :=
  ∃ x y d, Projective.plus (Links K) e e e d ∧ K x y d
```

### [cb_cube](ReturnCubicGapImage.lean#L49)

Definition

```lean
def cb_cube (Q : X → X → Prop) (e f : X) : Prop :=
  ∃ x y d, Times Q e f x x y ∧ Times Q e f y x d ∧ Plus Q e f e e d
```

### [cb_column](ReturnCubicGapImage.lean#L54)

Theorem

```lean
theorem cb_column (p : Spine Q e f o) (d : X) :
    (∃ x, Radial Q e x ∧ Dual Q e true x e d) ↔
      ∃ x y, Times Q e f x x y ∧ Times Q e f y x d
```

### [cb_range](ReturnCubicGapImage.lean#L69)

Theorem

```lean
theorem cb_range (p : Spine Q e f o) (d : X) :
    (∃ x y, Dual Q e true x y d) ↔
      ∃ x y, Times Q e f x x y ∧ Times Q e f y x d
```

### [cb_image_of](ReturnCubicGapImage.lean#L82)

Theorem

```lean
theorem cb_image_of (r : ReturnsAt K e f o) (g : Equivalent Q (Links K))
    (p : Spine Q e f o) : cb_target K e ↔ cb_cube Q e f
```

### [cb_image_start](ReturnCubicGapImage.lean#L95)

Theorem

```lean
theorem cb_image_start (s : Start Q e f o) :
    cb_target (Dual Q e true) e ↔ cb_cube Q e f
```

### [cb_image_law](ReturnCubicGapImage.lean#L102)

Theorem

```lean
theorem cb_image_law (h : rf_law Q e o) :
    cb_target (Dual Q e true) e ↔ ∀ f, Start Q e f o → cb_cube Q e f
```

## ReturnCubicGapTransfer

### [cb_target_iff](ReturnCubicGapTransfer.lean#L49)

Theorem

```lean
theorem cb_target_iff (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (bridge : ∃ T, Bridge (Links K) (Links C) T) :
    cb_target K e ↔ cb_target C E
```

### [cb_frame](ReturnCubicGapTransfer.lean#L66)

Theorem

```lean
theorem cb_frame (h : rf_solution Q e K L) (u : cx_frame K e P a₁ b₁ c₁) :
    cb_target K e ↔ cb_cube P a₁ b₁
```

### [cb_separate](ReturnCubicGapTransfer.lean#L74)

Theorem

```lean
theorem cb_separate (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (miss : ¬ cb_target K e) (hit : cb_target C E)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (¬ ir_carry T K C) ∧ (¬ ir_carry T L D')
```

### [cb_lines](ReturnCubicGapTransfer.lean#L84)

Theorem

```lean
theorem cb_lines (h : rf_law Q e o) (s : Start Q e f o)
    (j : rf_law R E O) (t : Start R E F O) (m : cx_line Q e f R E F T) :
    cb_cube Q e f ↔ cb_cube R E F
```

## ReturnCubicGapFields

### [cb_field_sign](ReturnCubicGapFields.lean#L25)

Theorem

```lean
theorem cb_field_sign (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a)) :
    letI
```

### [cb_field_law](ReturnCubicGapFields.lean#L50)

Theorem

```lean
theorem cb_field_law (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a)) :
    letI
```

### [cb_field_target](ReturnCubicGapFields.lean#L69)

Theorem

```lean
theorem cb_field_target (x : F) (h : x*x*x = Fld.one + Fld.one) :
    cb_target (Dual (Concise.ClaudeModel.Q : Pt F → Pt F → Prop) pe true) pe
```

### [cb_field_lift](ReturnCubicGapFields.lean#L78)

Theorem

```lean
theorem cb_field_lift (real : ∀ a : F, a† = a)
    (x : F) (h : x*x*x = Fld.one + Fld.one) :
    letI
```

### [cb_fields](ReturnCubicGapFields.lean#L89)

Theorem

```lean
theorem cb_fields (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : F, x*x*x = Fld.one + Fld.one) :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution Q e K L ∧ cb_target K e
```

## ReturnCubicGapModel

### [cb_omission](ReturnCubicGapModel.lean#L50)

Theorem

```lean
theorem cb_omission {G : Type} [Fld G] (gap : ∀ t : G, t*t*t ≠ Fld.one + Fld.one) :
    let K := Entries (compactPoint (F:=G))
    ∃ d, Plus (Links K) pe pf pe pe d ∧ ∀ x y, ¬ K x y d
```

### [cb_model](ReturnCubicGapModel.lean#L63)

Theorem

```lean
theorem cb_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o d : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
      rf_solution (Links K) e K L ∧ rf_observe (Links K) e K L ∧
      Plus (Links K) e f e e d ∧ (∀ x y, ¬ K x y d) ∧
      (∀ a, Radial (Links K) e a → ∃ b, Times (Links K) e f b b a) ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧ Expands K K ∧
      (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1))
```

## ReturnCubicGapRecord

### [cb_closed](ReturnCubicGapRecord.lean#L50)

Theorem

```lean
theorem cb_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o d : X) (A : Nat → X → Prop),
      rf_solution (Links K) e K L ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
      Plus (Links K) e f e e d ∧ cb_constructible (Links K) e f o d ∧
      (∃ b, Times (Links K) e f b b d) ∧ ¬ cb_target K e ∧ ¬ cb_cube (Links K) e f ∧
      (∃ m, ∀ n, m ≤ n → A n d) ∧ (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))) ∧
      (∀ n, fold_record K n (¬ cb_target K e ∧ ¬ cb_cube (Links K) e f))
```

### [cb_obstruction](ReturnCubicGapRecord.lean#L74)

Theorem

```lean
theorem cb_obstruction (h : rf_solution Q e K L) (hit : cb_target K e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E : Y) (C D' : Y → Y → Y → Prop), rf_solution R E C D' ∧
      ¬ cb_target C E ∧ ∀ G : Y → X → Prop, (∀ y, ∃ x, G y x) → (∀ x, ∃ y, G y x) →
        (¬ ir_carry G C K) ∧ (¬ ir_carry G D' L)
```

### [cb_distinct](ReturnCubicGapRecord.lean#L85)

Theorem

```lean
theorem cb_distinct {B : Type} [Fld B] (real : ∀ a : B, a† = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one) :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D')
```
