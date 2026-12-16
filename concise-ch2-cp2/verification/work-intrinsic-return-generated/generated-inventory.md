# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [generated-audit.json](generated-audit.json).

## ReturnGeneratedBase

### [ge_map](ReturnGeneratedBase.lean#L50)

Definition

```lean
def ge_map (Q : X → X → Prop) (e f o : X) (P : G → X → Prop) : Prop :=
  (∀ a, ∃ x, P a x) ∧
  (∀ {a x y}, P a x → P a y → x=y) ∧
  (∀ {a x}, P a x → Adjoint Q e f x x) ∧
  P Base.zero o ∧ P Base.one e ∧
  (∀ {a b x y z}, P a x → P b y → P (a+b) z → Plus Q e f x y z) ∧
  (∀ {a b x y z}, P a x → P b y → P (a*b) z → Times Q e f x y z)
```

### [ge_ordered](ReturnGeneratedBase.lean#L58)

Definition

```lean
def ge_ordered (Q : X → X → Prop) (e f o : X) (P : G → X → Prop) : Prop :=
  ge_map Q e f o P ∧ ∀ {a x}, P a x → Base.pos a → SquareValue Q e f x
```

### [ge_single](ReturnGeneratedBase.lean#L61)

Theorem

```lean
theorem ge_single (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₁ y) : x=y
```

### [ge_fixed](ReturnGeneratedBase.lean#L63)

Theorem

```lean
theorem ge_fixed (m : ge_map Q e f o P) (i : P a₁ x) : Adjoint Q e f x x
```

### [ge_zero](ReturnGeneratedBase.lean#L66)

Theorem

```lean
theorem ge_zero (m : ge_map Q e f o P) : P Base.zero o
```

### [ge_one](ReturnGeneratedBase.lean#L68)

Theorem

```lean
theorem ge_one (m : ge_map Q e f o P) : P Base.one e
```

### [ge_plus](ReturnGeneratedBase.lean#L70)

Theorem

```lean
theorem ge_plus (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ y) (k : P (a₁+a₂) z) :
    Plus Q e f x y z
```

### [ge_times](ReturnGeneratedBase.lean#L73)

Theorem

```lean
theorem ge_times (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ y) (k : P (a₁*a₂) z) :
    Times Q e f x y z
```

### [ge_neg](ReturnGeneratedBase.lean#L76)

Theorem

```lean
theorem ge_neg (m : ge_map Q e f o P) (i : P a₁ x) (j : P (-a₁) y) :
    Plus Q e f x y o
```

## ReturnGeneratedCone

### [ge_null](ReturnGeneratedCone.lean#L49)

Theorem

```lean
theorem ge_null (s : Start Q e f o) (m : ge_map Q e f o P) (i : P a₁ o) :
    a₁ = Base.zero
```

### [ge_inj](ReturnGeneratedCone.lean#L59)

Theorem

```lean
theorem ge_inj (s : Start Q e f o) (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ x) :
    a₁ = a₂
```

### [ge_cone](ReturnGeneratedCone.lean#L68)

Definition

```lean
def ge_cone (Q : X → X → Prop) (e f : X) (P : G → X → Prop) (a : G) :=
  ∃ x, P a x ∧ SquareValue Q e f x
```

### [ge_add_pos](ReturnGeneratedCone.lean#L71)

Theorem

```lean
theorem ge_add_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) :
    ge_cone Q e f P (a₁+a₂)
```

### [ge_mul_pos](ReturnGeneratedCone.lean#L79)

Theorem

```lean
theorem ge_mul_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) :
    ge_cone Q e f P (a₁*a₂)
```

### [ge_cancel_pos](ReturnGeneratedCone.lean#L87)

Theorem

```lean
theorem ge_cancel_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) (eq : a₁+a₂ = Base.zero) :
    a₁ = Base.zero
```

### [ge_sign](ReturnGeneratedCone.lean#L95)

Theorem

```lean
theorem ge_sign (h : rf_law Q e o) (s : Start Q e f o) (m : ge_map Q e f o P)
    (a : G) : ge_cone Q e f P a ∨ ge_cone Q e f P (-a)
```

### [ge_dominates](ReturnGeneratedCone.lean#L105)

Theorem

```lean
theorem ge_dominates (h : rf_law Q e o) (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P (a₁*a₁ + -(a₂*a₂))) :
    ge_cone Q e f P (a₁+a₂)
```

### [ge_positive_iff](ReturnGeneratedCone.lean#L121)

Theorem

```lean
theorem ge_positive_iff (s : Start Q e f o) (t : Concise.FieldModel.Ordered.Total G)
    (m : ge_ordered Q e f o P) (i : P a₁ x) :
    Base.pos a₁ ↔ SquareValue Q e f x
```

## ReturnGeneratedRationalNumbers

### [ge_rat_num_single](ReturnGeneratedRationalNumbers.lean#L53)

Theorem

```lean
theorem ge_rat_num_single (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f α y) : x = y
```

### [ge_rat_num_fixed](ReturnGeneratedRationalNumbers.lean#L58)

Theorem

```lean
theorem ge_rat_num_fixed (p : Spine Q e f o) (hx : Numeral Q e f α x) :
    Adjoint Q e f x x
```

### [ge_rat_num_add](ReturnGeneratedRationalNumbers.lean#L64)

Theorem

```lean
theorem ge_rat_num_add (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f β y) : ∃ z, Numeral Q e f (α+β) z ∧ Plus Q e f x y z
```

### [ge_rat_num_mul](ReturnGeneratedRationalNumbers.lean#L75)

Theorem

```lean
theorem ge_rat_num_mul (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f β y) : ∃ z, Numeral Q e f (α*β) z ∧ Times Q e f x y z
```

### [ge_rat_num](ReturnGeneratedRationalNumbers.lean#L91)

Definition

```lean
def ge_rat_num (Q : X → X → Prop) (e f : X) (u₀ : Rational.Diff) (x : X) : Prop :=
  ∃ a b, Numeral Q e f u₀.a a ∧ Numeral Q e f u₀.b b ∧ Plus Q e f b x a
```

### [ge_rat_num_total](ReturnGeneratedRationalNumbers.lean#L94)

Theorem

```lean
theorem ge_rat_num_total (p : Spine Q e f o) (u₀ : Rational.Diff) :
    ∃ x, ge_rat_num Q e f u₀ x
```

### [ge_rat_num_axis](ReturnGeneratedRationalNumbers.lean#L101)

Theorem

```lean
theorem ge_rat_num_axis (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x) :
    Radial Q e x
```

### [ge_rat_num_equal](ReturnGeneratedRationalNumbers.lean#L106)

Theorem

```lean
theorem ge_rat_num_equal (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : u₀.bal v₀) : x=y
```

### [ge_rat_num_sum](ReturnGeneratedRationalNumbers.lean#L119)

Theorem

```lean
theorem ge_rat_num_sum (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : Plus Q e f x y z) :
    ge_rat_num Q e f (u₀+v₀) z
```

### [ge_rat_num_scale](ReturnGeneratedRationalNumbers.lean#L128)

Theorem

```lean
theorem ge_rat_num_scale (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : Numeral Q e f β y) (h : Times Q e f x y z) :
    ge_rat_num Q e f (u₀.scale β) z
```

## ReturnGeneratedRationalRaw

### [ge_rat_num_neg](ReturnGeneratedRationalRaw.lean#L52)

Theorem

```lean
theorem ge_rat_num_neg (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (neg : Plus Q e f y x o) : ge_rat_num Q e f (-u₀) y
```

### [ge_rat_num_product](ReturnGeneratedRationalRaw.lean#L61)

Theorem

```lean
theorem ge_rat_num_product (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : Times Q e f x y z) :
    ge_rat_num Q e f (u₀*v₀) z
```

### [ge_rat_raw](ReturnGeneratedRationalRaw.lean#L80)

Definition

```lean
def ge_rat_raw (Q : X → X → Prop) (e f : X) (r₀ : Rational.Raw) (x : X) : Prop :=
  ∃ d n, Numeral Q e f r₀.den d ∧ ge_rat_num Q e f r₀.num n ∧ Times Q e f d x n
```

### [ge_rat_raw_total](ReturnGeneratedRationalRaw.lean#L83)

Theorem

```lean
theorem ge_rat_raw_total (s : Start Q e f o) (r₀ : Rational.Raw) :
    ∃ x, ge_rat_raw Q e f r₀ x
```

### [ge_rat_raw_axis](ReturnGeneratedRationalRaw.lean#L92)

Theorem

```lean
theorem ge_rat_raw_axis (hx : ge_rat_raw Q e f r₀ x) : Radial Q e x
```

### [ge_rat_raw_joint](ReturnGeneratedRationalRaw.lean#L97)

Theorem

```lean
theorem ge_rat_raw_joint (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) :
    ∃ k u v, Numeral Q e f (r₀.den*s₀.den) k ∧
      ge_rat_num Q e f (r₀.num.scale s₀.den) u ∧
      ge_rat_num Q e f (s₀.num.scale r₀.den) v ∧
      Times Q e f k x u ∧ Times Q e f k y v
```

### [ge_rat_raw_equal](ReturnGeneratedRationalRaw.lean#L111)

Theorem

```lean
theorem ge_rat_raw_equal (s : Start Q e f o)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y)
    (eq : Rational.Raw.eqv r₀ s₀) : x=y
```

### [ge_rat_raw_sum](ReturnGeneratedRationalRaw.lean#L121)

Theorem

```lean
theorem ge_rat_raw_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) (h : Plus Q e f x y z) :
    ge_rat_raw Q e f (Rational.Raw.plus r₀ s₀) z
```

### [ge_rat_raw_product](ReturnGeneratedRationalRaw.lean#L128)

Theorem

```lean
theorem ge_rat_raw_product (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) (h : Times Q e f x y z) :
    ge_rat_raw Q e f (Rational.Raw.times r₀ s₀) z
```

## ReturnGeneratedRational

### [ge_rat_raw_fixed](ReturnGeneratedRational.lean#L54)

Theorem

```lean
theorem ge_rat_raw_fixed (s : Start Q e f o) (hx : ge_rat_raw Q e f r₀ x) :
    Adjoint Q e f x x
```

### [ge_rat_raw_order](ReturnGeneratedRational.lean#L71)

Theorem

```lean
theorem ge_rat_raw_order (s : Start Q e f o) (hx : ge_rat_raw Q e f r₀ x)
    (nn : r₀.num.nn) : SquareValue Q e f x
```

### [ge_rat_image](ReturnGeneratedRational.lean#L83)

Definition

```lean
def ge_rat_image (Q : X → X → Prop) (e f : X) (q : Rational.Q) (x : X) : Prop :=
  ∃ r₀, Rational.pack r₀ = q ∧ ge_rat_raw Q e f r₀ x
```

### [ge_rat_image_single](ReturnGeneratedRational.lean#L86)

Theorem

```lean
theorem ge_rat_image_single (s : Start Q e f o) {q : Rational.Q}
    (hx : ge_rat_image Q e f q x) (hy : ge_rat_image Q e f q y) : x=y
```

### [ge_rat_map](ReturnGeneratedRational.lean#L92)

Theorem

```lean
theorem ge_rat_map (s : Start Q e f o) : ge_map Q e f o (ge_rat_image Q e f)
```

### [ge_rational](ReturnGeneratedRational.lean#L122)

Theorem

```lean
theorem ge_rational (s : Start Q e f o) :
    ∃ P : Rational.Q → X → Prop, ge_ordered Q e f o P
```

## ReturnGeneratedQuadratic

### [ge_quad_product](ReturnGeneratedQuadratic.lean#L51)

Theorem

```lean
theorem ge_quad_product (p : Spine Q e f o)
    (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Times Q e f a c x) (bd : Times Q e f b d y)
    (ad : Times Q e f a d z) (bc : Times Q e f b c w)
    (diag : Plus Q e f x y i) (cross : Plus Q e f z w j)
    (sum : Plus Q e f i j k) : Times Q e f u v k
```

### [ge_quad_eval](ReturnGeneratedQuadratic.lean#L69)

Definition

```lean
def ge_quad_eval (Q : X → X → Prop) (e f r : X) (P : G → X → Prop)
    (t : Ordered.Total G) (D : Ordered.Rad G) (u : Ordered.Ext t D) (x : X) : Prop :=
  ∃ a b c, P u.re a ∧ P u.im b ∧ Times Q e f b r c ∧ Plus Q e f a c x
```

### [ge_quad_add](ReturnGeneratedQuadratic.lean#L75)

Theorem

```lean
theorem ge_quad_add (p : Spine Q e f o) (m : ge_map Q e f o P)
    (hx : ge_quad_eval Q e f r P τ δ u₁ x) (hy : ge_quad_eval Q e f r P τ δ u₂ y)
    (hz : ge_quad_eval Q e f r P τ δ (u₁+u₂) z) : Plus Q e f x y z
```

### [ge_quad_mul](ReturnGeneratedQuadratic.lean#L84)

Theorem

```lean
theorem ge_quad_mul (s : Start Q e f o) (m : ge_map Q e f o P)
    (da : P δ.d a) (rr : Times Q e f r r a)
    (hx : ge_quad_eval Q e f r P τ δ u₁ x) (hy : ge_quad_eval Q e f r P τ δ u₂ y)
    (hz : ge_quad_eval Q e f r P τ δ (u₁*u₂) z) : Times Q e f x y z
```

### [ge_quadratic](ReturnGeneratedQuadratic.lean#L109)

Theorem

```lean
theorem ge_quadratic (s : Start Q e f o) (m : ge_map Q e f o P)
    (t : Ordered.Total G) (D : Ordered.Rad G) (da : P D.d a)
    (rr : Times Q e f r r a) (ar : Adjoint Q e f r r) :
    ∃ T : Ordered.Ext t D → X → Prop, ge_map Q e f o T ∧
      T (Ordered.Ext.mk Base.zero Base.one) r ∧
      ∀ b x, P b x → T ((Ordered.emb t D).send b) x
```

## ReturnGeneratedStep

### [ge_root](ReturnGeneratedStep.lean#L52)

Theorem

```lean
theorem ge_root (h : rf_law Q e o) (s : Start Q e f o) (p : SquareValue Q e f a) :
    ∃ r, SquareValue Q e f r ∧ Times Q e f r r a
```

### [ge_ext_pos](ReturnGeneratedStep.lean#L63)

Theorem

```lean
theorem ge_ext_pos (h : rf_law Q e o) (s : Start Q e f o)
    (t : Total G) (D : Rad G) {T : Ext t D → X → Prop}
    (m : ge_map Q e f o T)
    (old : ∀ a, Base.pos a → ge_cone Q e f T ((emb t D).send a))
    (root : ge_cone Q e f T (Ext.mk Base.zero Base.one)) :
    ge_ordered Q e f o T
```

### [ge_step](ReturnGeneratedStep.lean#L103)

Theorem

```lean
theorem ge_step (h : rf_law Q e o) (s : Start Q e f o) (t : Total G) (D : Rad G)
    (m : ge_ordered Q e f o P) : ∃ T : Ext t D → X → Prop, ge_ordered Q e f o T
```

## ReturnGeneratedTower

### [ge_insert](ReturnGeneratedTower.lean#L51)

Theorem

```lean
theorem ge_insert (h : rf_law Q e o) (s : Start Q e f o) (A : Floor) (a : A.L.F)
    (k : ∃ P : A.L.F → X → Prop, ge_ordered Q e f o P) :
    ∃ T : (insertRoot A a).B.L.F → X → Prop, ge_ordered Q e f o T
```

### [ge_insert_both](ReturnGeneratedTower.lean#L66)

Theorem

```lean
theorem ge_insert_both (h : rf_law Q e o) (s : Start Q e f o) (A : Floor) (a : A.L.F)
    (k : ∃ P : A.L.F → X → Prop, ge_ordered Q e f o P) :
    ∃ T : (both A a).B.L.F → X → Prop, ge_ordered Q e f o T
```

### [ge_stage](ReturnGeneratedTower.lean#L74)

Theorem

```lean
theorem ge_stage (h : rf_law Q e o) (s : Start Q e f o) (n : Nat) :
    ∃ P : series.At n → X → Prop, ge_ordered Q e f o P
```

## ReturnGeneratedStagesBase

### [ge_restrict](ReturnGeneratedStagesBase.lean#L24)

Theorem

```lean
theorem ge_restrict {P : H → X → Prop} (i : Emb G H)
    (pos : ∀ a, Base.pos a → Base.pos (i.send a)) (m : ge_ordered Q e f o P) :
    ge_ordered Q e f o (fun a x => P (i.send a) x)
```

## ReturnGeneratedStagesInduction

### [ge_induction](ReturnGeneratedStagesInduction.lean#L13)

Definition

```lean
def ge_induction (G : Type) [Base G] : Prop :=
  ∀ U : G → Prop, U Base.zero → U Base.one →
    (∀ {a b}, U a → U b → U (a+b)) →
    (∀ {a}, U a → U (-a)) →
    (∀ {a b}, U a → U b → U (a*b)) →
    (∀ {a}, U a → a ≠ Base.zero → U (Base.inv a)) →
    (∀ {a}, U (a*a) → Base.pos a → U a) → ∀ a, U a
```

### [ge_rational_induction](ReturnGeneratedStagesInduction.lean#L21)

Theorem

```lean
theorem ge_rational_induction : ge_induction Rational.Q
```

### [ge_induction_image](ReturnGeneratedStagesInduction.lean#L40)

Theorem

```lean
theorem ge_induction_image (g : ge_induction G) (i : Emb G H)
    (pos : ∀ a, Base.pos a → Base.pos (i.send a)) (U : H → Prop)
    (z : U Base.zero) (o : U Base.one)
    (add : ∀ {a b}, U a → U b → U (a+b)) (neg : ∀ {a}, U a → U (-a))
    (mul : ∀ {a b}, U a → U b → U (a*b))
    (inv : ∀ {a}, U a → a ≠ Base.zero → U (Base.inv a))
    (root : ∀ {a}, U (a*a) → Base.pos a → U a) : ∀ a, U (i.send a)
```

### [ge_quadratic_induction](ReturnGeneratedStagesInduction.lean#L58)

Theorem

```lean
theorem ge_quadratic_induction (s : Total G) (D : Rad G) (g : ge_induction G) :
    ge_induction (Ext s D)
```

### [ge_insert_induction](ReturnGeneratedStagesInduction.lean#L78)

Theorem

```lean
theorem ge_insert_induction (A : Floor) (x : A.L.F) (g : ge_induction A.L.F) :
    ge_induction (insertRoot A x).B.L.F
```

### [ge_both_induction](ReturnGeneratedStagesInduction.lean#L90)

Theorem

```lean
theorem ge_both_induction (A : Floor) (x : A.L.F) (g : ge_induction A.L.F) :
    ge_induction (both A x).B.L.F
```

### [ge_stage_induction](ReturnGeneratedStagesInduction.lean#L95)

Theorem

```lean
theorem ge_stage_induction (n : Nat) : ge_induction (series.At n)
```

## ReturnGeneratedStages

### [ge_common](ReturnGeneratedStages.lean#L35)

Theorem

```lean
theorem ge_common (s : Start Q e f o) {G : Type} [Base G] (g : ge_induction G)
    {P W : G → X → Prop} (m : ge_ordered Q e f o P) (k : ge_ordered Q e f o W) :
    ∀ a, ∃ x, P a x ∧ W a x ∧ cb_constructible Q e f o x
```

### [ge_agree](ReturnGeneratedStages.lean#L76)

Theorem

```lean
theorem ge_agree (s : Start Q e f o) (n : Nat)
    {P W : series.At n → X → Prop} (m : ge_ordered Q e f o P) (k : ge_ordered Q e f o W)
    {a : series.At n} {x y : X} (i : P a x) (j : W a y) : x=y
```

### [ge_generated](ReturnGeneratedStages.lean#L82)

Theorem

```lean
theorem ge_generated (s : Start Q e f o) (n : Nat)
    {P : series.At n → X → Prop} (m : ge_ordered Q e f o P)
    {a : series.At n} {x : X} (i : P a x) : cb_constructible Q e f o x
```

## ReturnGeneratedCoherence

### [ge_read](ReturnGeneratedCoherence.lean#L52)

Definition

```lean
def ge_read (Q : X → X → Prop) (e f o : X) (u : series.Limit) (x : X) :=
  ∃ (n : Nat) (a : series.At n) (P : series.At n → X → Prop),
    ge_ordered Q e f o P ∧ P a x ∧ series.atStage n a = u
```

### [ge_raise](ReturnGeneratedCoherence.lean#L57)

Theorem

```lean
theorem ge_raise (s : Start Q e f o) {n m : Nat} (le : n ≤ m)
    {P : series.At n → X → Prop} (y : ge_ordered Q e f o P)
    {a : series.At n} (i : P a x) :
    ∃ b : series.At m, series.atStage m b = series.atStage n a ∧
      ∀ T : series.At m → X → Prop, ge_ordered Q e f o T → T b x
```

### [ge_read_single](ReturnGeneratedCoherence.lean#L75)

Theorem

```lean
theorem ge_read_single (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o α y) : x=y
```

### [ge_at](ReturnGeneratedCoherence.lean#L85)

Theorem

```lean
theorem ge_at (h : rf_law Q e o) (s : Start Q e f o) {n : Nat}
    {P : series.At n → X → Prop} (m : ge_ordered Q e f o P)
    {a : series.At n} : ge_read Q e f o (series.atStage n a) x ↔ P a x
```

### [ge_total](ReturnGeneratedCoherence.lean#L92)

Theorem

```lean
theorem ge_total (h : rf_law Q e o) (s : Start Q e f o) (α : series.Limit) :
    ∃ x, ge_read Q e f o α x
```

### [ge_read_inj](ReturnGeneratedCoherence.lean#L99)

Theorem

```lean
theorem ge_read_inj (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β x) : α=β
```

## ReturnGeneratedArithmetic

### [ge_read_zero](ReturnGeneratedArithmetic.lean#L52)

Theorem

```lean
theorem ge_read_zero (h : rf_law Q e o) (s : Start Q e f o) :
    ge_read Q e f o series.zero o
```

### [ge_read_one](ReturnGeneratedArithmetic.lean#L58)

Theorem

```lean
theorem ge_read_one (h : rf_law Q e o) (s : Start Q e f o) :
    ge_read Q e f o series.one e
```

### [ge_read_pos](ReturnGeneratedArithmetic.lean#L64)

Theorem

```lean
theorem ge_read_pos (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) : nonneg α ↔ SquareValue Q e f x
```

### [ge_read_plus](ReturnGeneratedArithmetic.lean#L70)

Theorem

```lean
theorem ge_read_plus (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o (series.add α β) z) : Plus Q e f x y z
```

### [ge_read_plus_iff](ReturnGeneratedArithmetic.lean#L78)

Theorem

```lean
theorem ge_read_plus_iff (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o γ z) : Plus Q e f x y z ↔ series.add α β = γ
```

### [ge_read_times](ReturnGeneratedArithmetic.lean#L87)

Theorem

```lean
theorem ge_read_times (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o (series.mul α β) z) : Times Q e f x y z
```

### [ge_read_times_iff](ReturnGeneratedArithmetic.lean#L95)

Theorem

```lean
theorem ge_read_times_iff (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o γ z) : Times Q e f x y z ↔ series.mul α β = γ
```

## ReturnGeneratedClosure

### [ge_positive_root](ReturnGeneratedClosure.lean#L52)

Theorem

```lean
theorem ge_positive_root (p : nonneg α) : ∃ β, nonneg β ∧ series.mul β β = α
```

### [ge_iff](ReturnGeneratedClosure.lean#L63)

Theorem

```lean
theorem ge_iff (h : rf_law Q e o) (s : Start Q e f o) (x : X) :
    (∃ α, ge_read Q e f o α x) ↔ cb_constructible Q e f o x
```

## ReturnGeneratedRigidity

### [ge_match](ReturnGeneratedRigidity.lean#L49)

Definition

```lean
def ge_match (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (T : X → Y → Prop) : Prop :=
  cx_ring Q e f R E F (cb_constructible Q e f o) (cb_constructible R E F O) T
```

### [ge_match_unit](ReturnGeneratedRigidity.lean#L53)

Theorem

```lean
theorem ge_match_unit (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) : T e E ∧ T o O
```

### [ge_match_single](ReturnGeneratedRigidity.lean#L58)

Theorem

```lean
theorem ge_match_single (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (xj : T x J) : I = J
```

### [ge_match_injective](ReturnGeneratedRigidity.lean#L63)

Theorem

```lean
theorem ge_match_injective (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yi : T y I) : x = y
```

### [ge_match_incidence](ReturnGeneratedRigidity.lean#L69)

Theorem

```lean
theorem ge_match_incidence (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) : Q x y ↔ R I J
```

### [ge_match_positive](ReturnGeneratedRigidity.lean#L82)

Theorem

```lean
theorem ge_match_positive (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (sx : SquareValue Q e f x) :
    SquareValue R E F I
```

### [ge_match_gap](ReturnGeneratedRigidity.lean#L92)

Theorem

```lean
theorem ge_match_gap (s : Start Q e f o) (cx : cb_constructible Q e f o x)
    (cy : cb_constructible Q e f o y) (add : Plus Q e f x d y) :
    cb_constructible Q e f o d
```

### [ge_match_order](ReturnGeneratedRigidity.lean#L102)

Theorem

```lean
theorem ge_match_order (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) (le : NormBelow Q e f x y) :
    NormBelow R E F I J
```

### [ge_match_order_iff](ReturnGeneratedRigidity.lean#L112)

Theorem

```lean
theorem ge_match_order_iff (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J
```

### [ge_match_common](ReturnGeneratedRigidity.lean#L130)

Theorem

```lean
theorem ge_match_common (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : ge_match Q e f o R E F O W)
    (hx : cb_constructible Q e f o x) : ∃ y, T x y ∧ W x y
```

### [ge_match_agreement](ReturnGeneratedRigidity.lean#L179)

Theorem

```lean
theorem ge_match_agreement (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : ge_match Q e f o R E F O W)
    (x : X) (y : Y) : T x y ↔ W x y
```

### [ge_match_restrict](ReturnGeneratedRigidity.lean#L192)

Theorem

```lean
theorem ge_match_restrict (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : cx_fixed Q e f R E F W)
    (x : X) (y : Y) : T x y ↔ W x y ∧ cb_constructible Q e f o x
```

## ReturnGeneratedCriterion

### [ge_exhaustive](ReturnGeneratedCriterion.lean#L47)

Definition

```lean
def ge_exhaustive (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ x, Adjoint Q e f x x → cb_constructible Q e f o x
```

### [ge_match_full](ReturnGeneratedCriterion.lean#L52)

Theorem

```lean
theorem ge_match_full (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (a : ge_exhaustive Q e f o)
    (b : ge_exhaustive R E F O) : cx_fixed Q e f R E F T
```

### [ge_exhaustive_iff](ReturnGeneratedCriterion.lean#L59)

Theorem

```lean
theorem ge_exhaustive_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O) (m : cx_fixed Q e f R E F T) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O
```

### [ge_preserved](ReturnGeneratedCriterion.lean#L75)

Theorem

```lean
theorem ge_preserved (h : rf_solution P a₁ K₁ L₁) (k : rf_solution P' a₂ K₂ L₂)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₂ a₂ R E F O)
    (same : ∃ G : Z → Z' → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
      ir_carry G K₁ K₂ ∧ ir_carry G L₁ L₂) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O
```

### [ge_frame_iff](ReturnGeneratedCriterion.lean#L83)

Theorem

```lean
theorem ge_frame_iff (h : rf_solution P a₁ K₁ L₁)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₁ a₁ R E F O) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O
```

### [ge_criterion](ReturnGeneratedCriterion.lean#L95)

Theorem

```lean
theorem ge_criterion (h : rf_solution P a₁ K₁ L₁) (k : rf_solution P' a₂ K₂ L₂)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₂ a₂ R E F O)
    (a : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T) :
    ge_exhaustive R E F O ↔
      ∃ G : Z → Z' → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K₁ K₂ ∧ ir_carry G L₁ L₂
```

## ReturnGeneratedComparison

### [ge_pair](ReturnGeneratedComparison.lean#L54)

Definition

```lean
def ge_pair (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (x : X) (y : Y) : Prop := ∃ α, ge_read Q e f o α x ∧ ge_read R E F O α y
```

### [ge_pair_match](ReturnGeneratedComparison.lean#L57)

Theorem

```lean
theorem ge_pair_match (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    ge_match Q e f o R E F O (ge_pair Q e f o R E F O)
```

### [ge_unique](ReturnGeneratedComparison.lean#L78)

Theorem

```lean
theorem ge_unique (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    ∃ T, ge_match Q e f o R E F O T ∧ T e E ∧ T o O ∧
      (∀ {x i j}, T x i → T x j → i=j) ∧ (∀ {x y i}, T x i → T y i → x=y) ∧
      (∀ {x y i j}, T x i → T y j →
        (Q x y ↔ R i j) ∧ (NormBelow Q e f x y ↔ NormBelow R E F i j)) ∧
      (∀ W, ge_match Q e f o R E F O W → ∀ x y, T x y ↔ W x y) ∧
      (∀ W, cx_fixed Q e f R E F W → ∀ x y, T x y ↔ W x y ∧ cb_constructible Q e f o x)
```

## ReturnGeneratedValues

### [ge_label](ReturnGeneratedValues.lean#L54)

Definition

```lean
def ge_label (sign : Bool) (α β : series.Limit) : series.Limit :=
  match sign with
  | true =>
    let a := series.add series.one (series.mul α β)
    series.mul (series.mul a a) a
  | false =>
    let a := series.add (series.neg (series.mul α β)) series.one
    series.inv (series.mul (series.mul a a) a)
```

### [ge_read_cube](ReturnGeneratedValues.lean#L63)

Theorem

```lean
theorem ge_read_cube (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (l : ge_read Q e f o (series.mul (series.mul α α) α) z) :
    Cube Q e x z
```

### [ge_read_inverse](ReturnGeneratedValues.lean#L71)

Theorem

```lean
theorem ge_read_inverse (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o (series.inv α) y) :
    (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y
```

### [ge_evaluate](ReturnGeneratedValues.lean#L86)

Theorem

```lean
theorem ge_evaluate (h : rf_law Q e o) (s : Start Q e f o) (sign : Bool)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (l : ge_read Q e f o (ge_label sign α β) z) : Dual Q e sign x y z
```

### [ge_value_iff](ReturnGeneratedValues.lean#L114)

Theorem

```lean
theorem ge_value_iff (h : rf_law Q e o) (s : Start Q e f o) (sign : Bool)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y) :
    Dual Q e sign x y z ↔ ge_read Q e f o (ge_label sign α β) z
```

## ReturnGeneratedTables

### [ge_output](ReturnGeneratedTables.lean#L52)

Theorem

```lean
theorem ge_output (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (sign : Bool)
    (m : ge_match Q e f o R E F O T)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign))
    (xi : T x I) (yj : T y J) : ∃ z w, K x y z ∧ C I J w ∧ T z w
```

### [ge_carry](ReturnGeneratedTables.lean#L65)

Theorem

```lean
theorem ge_carry (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (sign : Bool)
    (m : ge_match Q e f o R E F O T)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ir_carry T K C
```

### [ge_tables](ReturnGeneratedTables.lean#L85)

Theorem

```lean
theorem ge_tables (h : rf_law Q e o) (s : Start Q e f o) (u : rf_observe Q e K L)
    (k : rf_law R E O) (t : Start R E F O) (v : rf_observe R E C D') :
    ∃ T, ge_match Q e f o R E F O T ∧
      (∀ W, ge_match Q e f o R E F O W → ∀ x y, T x y ↔ W x y) ∧
      ir_carry T K C ∧ ir_carry T L D' ∧
      (∀ {x y i j}, T x i → T y j →
        (∃ z w, K x y z ∧ C i j w ∧ T z w) ∧
        (∃ z w, L x y z ∧ D' i j w ∧ T z w))
```

## ReturnGeneratedFirst

### [ge_first_ordered](ReturnGeneratedFirst.lean#L20)

Theorem

```lean
theorem ge_first_ordered (n : Nat) :
    ge_ordered (Concise.ClaudeModel.Q : Pt Euclid.Complex → Pt Euclid.Complex → Prop)
      pe pf po (fun a : series.At n => fun x =>
        x = (Cplx.ofReal (F:=Euclid.Line) (series.atStage n a), Fld.zero))
```

### [ge_first_generated](ReturnGeneratedFirst.lean#L53)

Theorem

```lean
theorem ge_first_generated (x : Pt Euclid.Complex)
    (h : Adjoint Concise.ClaudeModel.Q pe pf x x) :
    cb_constructible Concise.ClaudeModel.Q pe pf po x
```

### [ge_first_gap](ReturnGeneratedFirst.lean#L67)

Theorem

```lean
theorem ge_first_gap :
    ¬ cb_cube (Concise.ClaudeModel.Q : Pt Euclid.Complex → Pt Euclid.Complex → Prop) pe pf
```

### [ge_first](ReturnGeneratedFirst.lean#L76)

Theorem

```lean
theorem ge_first :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o ∧ Start Q e f o ∧
      (∀ x, Adjoint Q e f x x → cb_constructible Q e f o x) ∧ ¬ cb_cube Q e f
```

## ReturnGeneratedSecond

### [ge_second_field](ReturnGeneratedSecond.lean#L23)

Theorem

```lean
theorem ge_second_field {B : Type} [Fld B] (real : ∀ a : B, Fld.conj a = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one) (l : Listing B) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d, Adjoint (Links K) e f x x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧ Plus (Links K) e f e e d
```

### [ge_second](ReturnGeneratedSecond.lean#L51)

Theorem

```lean
theorem ge_second :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d, Adjoint (Links K) e f x x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧ Plus (Links K) e f e e d
```

## ReturnGeneratedWitness

### [ge_outside](ReturnGeneratedWitness.lean#L54)

Theorem

```lean
theorem ge_outside (h : rf_law Q e o) (s : Start Q e f o)
    (u : Times Q e f x x y) (v : Times Q e f y x d) (w : Plus Q e f e e d) :
    ¬ cb_constructible Q e f o x
```

### [ge_strict](ReturnGeneratedWitness.lean#L68)

Theorem

```lean
theorem ge_strict :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d,
        Adjoint (Links K) e f x x ∧ ¬ cb_constructible (Links K) e f o x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧
        Plus (Links K) e f e e d ∧ cu_read K A d
```

## ReturnGeneratedClassification

### [ge_classification](ReturnGeneratedClassification.lean#L54)

Theorem

```lean
theorem ge_classification :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X) (K L : X → X → X → Prop),
      rf_solution Q e K L ∧ cx_frame K e Q e f o ∧ ge_exhaustive Q e f o ∧
      ¬ cb_target K e ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
      ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z), cx_frame C E P a b c →
        (ge_exhaustive P a b c ↔
         ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
           ir_carry G K C ∧ ir_carry G L D)
```

### [ge_failure](ReturnGeneratedClassification.lean#L70)

Theorem

```lean
theorem ge_failure :
    ¬ (∀ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o → Start Q e f o → ge_exhaustive Q e f o)
```

## ReturnGeneratedRecord

### [ge_boundary](ReturnGeneratedRecord.lean#L53)

Theorem

```lean
theorem ge_boundary :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O t : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop) (T : X → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ ir_carry T K C ∧ ir_carry T L D ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E t ∧ T d t ∧
      (¬ cu_read K S d) ∧ cu_read C A t ∧
      (∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D))
```

### [ge_record](ReturnGeneratedRecord.lean#L72)

Theorem

```lean
theorem ge_record (h : cu_history K L e f o S) (k : cu_history C D' E F O A') (n m : Nat) :
    fold_record K n (fold_record L m
      ((∃ T, ge_match (Links K) e f o (Links C) E F O T ∧
          (∀ W, ge_match (Links K) e f o (Links C) E F O W → ∀ x y, T x y ↔ W x y) ∧
          ir_carry T K C ∧ ir_carry T L D') ∧
       (¬ ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z),
          rf_law P a c → Start P a b c → ge_exhaustive P a b c) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
