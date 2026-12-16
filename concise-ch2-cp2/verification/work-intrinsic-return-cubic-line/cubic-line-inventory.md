# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [cubic-line-audit.json](cubic-line-audit.json).

## ReturnCubicLineData

### [cu_scalar](ReturnCubicLineData.lean#L15)

Definition

```lean
def cu_scalar (a : F) : F × F × F := (a,𝟘,𝟘)
```

### [cu_plus](ReturnCubicLineData.lean#L17)

Definition

```lean
def cu_plus (x y : F × F × F) : F × F × F :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
```

### [cu_neg](ReturnCubicLineData.lean#L20)

Definition

```lean
def cu_neg (x : F × F × F) : F × F × F :=
  (-x.1, -x.2.1, -x.2.2)
```

### [cu_mul](ReturnCubicLineData.lean#L23)

Definition

```lean
def cu_mul (x y : F × F × F) : F × F × F :=
  (x.1*y.1 + ((Base.one : F)+Base.one)*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1 + x.2.1*y.1 + ((Base.one : F)+Base.one)*(x.2.2*y.2.2),
   x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1)
```

### [cu_adj](ReturnCubicLineData.lean#L28)

Definition

```lean
def cu_adj (x : F × F × F) : F × F × F :=
  (x.1*x.1 + -(((Base.one : F)+Base.one)*(x.2.1*x.2.2)),
   ((Base.one : F)+Base.one)*(x.2.2*x.2.2) + -(x.1*x.2.1),
   x.2.1*x.2.1 + -(x.1*x.2.2))
```

### [cu_norm](ReturnCubicLineData.lean#L33)

Definition

```lean
def cu_norm (x : F × F × F) : F :=
  (cu_mul x (cu_adj x)).1
```

### [cu_inv](ReturnCubicLineData.lean#L36)

Definition

```lean
def cu_inv (x : F × F × F) : F × F × F :=
  cu_mul (cu_scalar (Base.inv (cu_norm x))) (cu_adj x)
```

## ReturnCubicLineAlgebra

### [cu_ext](ReturnCubicLineAlgebra.lean#L14)

Theorem

```lean
theorem cu_ext {x y : F × F × F} (a : x.1 = y.1) (b : x.2.1 = y.2.1)
    (c : x.2.2 = y.2.2) : x = y
```

### [cu_add_assoc](ReturnCubicLineAlgebra.lean#L20)

Theorem

```lean
theorem cu_add_assoc (x y z : F × F × F) :
    cu_plus (cu_plus x y) z = cu_plus x (cu_plus y z)
```

### [cu_add_comm](ReturnCubicLineAlgebra.lean#L24)

Theorem

```lean
theorem cu_add_comm (x y : F × F × F) : cu_plus x y = cu_plus y x
```

### [cu_add_zero](ReturnCubicLineAlgebra.lean#L27)

Theorem

```lean
theorem cu_add_zero (x : F × F × F) : cu_plus x (cu_scalar Base.zero) = x
```

### [cu_add_neg](ReturnCubicLineAlgebra.lean#L30)

Theorem

```lean
theorem cu_add_neg (x : F × F × F) : cu_plus x (cu_neg x) = cu_scalar Base.zero
```

### [cu_mul_assoc](ReturnCubicLineAlgebra.lean#L33)

Theorem

```lean
theorem cu_mul_assoc (x y z : F × F × F) :
    cu_mul (cu_mul x y) z = cu_mul x (cu_mul y z)
```

### [cu_mul_comm](ReturnCubicLineAlgebra.lean#L37)

Theorem

```lean
theorem cu_mul_comm (x y : F × F × F) : cu_mul x y = cu_mul y x
```

### [cu_mul_one](ReturnCubicLineAlgebra.lean#L40)

Theorem

```lean
theorem cu_mul_one (x : F × F × F) : cu_mul x (cu_scalar Base.one) = x
```

### [cu_mul_add](ReturnCubicLineAlgebra.lean#L43)

Theorem

```lean
theorem cu_mul_add (x y z : F × F × F) :
    cu_mul x (cu_plus y z) = cu_plus (cu_mul x y) (cu_mul x z)
```

### [cu_one_ne_zero](ReturnCubicLineAlgebra.lean#L47)

Theorem

```lean
theorem cu_one_ne_zero : cu_scalar (Base.one : F) ≠ cu_scalar Base.zero
```

### [cu_scalar_mul](ReturnCubicLineAlgebra.lean#L50)

Theorem

```lean
theorem cu_scalar_mul (a b : F) :
    cu_mul (cu_scalar a) (cu_scalar b) = cu_scalar (a*b)
```

### [cu_mul_adj](ReturnCubicLineAlgebra.lean#L54)

Theorem

```lean
theorem cu_mul_adj (x : F × F × F) : cu_mul x (cu_adj x) = cu_scalar (cu_norm x)
```

### [cu_adj_mul](ReturnCubicLineAlgebra.lean#L60)

Theorem

```lean
theorem cu_adj_mul (x y : F × F × F) :
    cu_adj (cu_mul x y) = cu_mul (cu_adj x) (cu_adj y)
```

### [cu_norm_mul](ReturnCubicLineAlgebra.lean#L65)

Theorem

```lean
theorem cu_norm_mul (x y : F × F × F) : cu_norm (cu_mul x y) = cu_norm x * cu_norm y
```

### [cu_norm_neg](ReturnCubicLineAlgebra.lean#L71)

Theorem

```lean
theorem cu_norm_neg (x : F × F × F) : cu_norm (cu_neg x) = -(cu_norm x)
```

### [cu_inv_zero](ReturnCubicLineAlgebra.lean#L74)

Theorem

```lean
theorem cu_inv_zero : cu_inv (cu_scalar (Base.zero : F)) = cu_scalar Base.zero
```

### [cu_cross_cube](ReturnCubicLineAlgebra.lean#L79)

Theorem

```lean
theorem cu_cross_cube (h : cb_missing F) (x y : F)
    (e : x*x*x = (Base.one + Base.one)*(y*y*y)) :
    x = Base.zero ∧ y = Base.zero
```

### [cu_eliminate](ReturnCubicLineAlgebra.lean#L98)

Theorem

```lean
theorem cu_eliminate (x : F × F × F) :
    let u := (cu_adj x).2.1
    let v := (cu_adj x).2.2
    u*u*u + -((Base.one + Base.one)*(v*v*v)) =
      ((Base.one + Base.one)*(x.2.2*x.2.2*x.2.2) + -(x.2.1*x.2.1*x.2.1))*cu_norm x
```

### [cu_norm_scalar](ReturnCubicLineAlgebra.lean#L106)

Theorem

```lean
theorem cu_norm_scalar (a : F) : cu_norm (cu_scalar a) = a*a*a
```

### [cu_norm_zero](ReturnCubicLineAlgebra.lean#L111)

Theorem

```lean
theorem cu_norm_zero (h : cb_missing F) (x : F × F × F) :
    cu_norm x = Base.zero ↔ x = cu_scalar Base.zero
```

### [cu_mul_inv](ReturnCubicLineAlgebra.lean#L136)

Theorem

```lean
theorem cu_mul_inv (h : cb_missing F) (x : F × F × F) (hx : x ≠ cu_scalar Base.zero) :
    cu_mul x (cu_inv x) = cu_scalar Base.one
```

## ReturnCubicLineDiscriminant

### [cu_pol](ReturnCubicLineDiscriminant.lean#L15)

Definition

```lean
def cu_pol (d a : F) := a*a*a + -(d*a + d*a + d*a)
```

### [cu_pol_norm](ReturnCubicLineDiscriminant.lean#L17)

Theorem

```lean
theorem cu_pol_norm (a b c : F) :
    cu_norm (a,b,c) = (b*b*b + b*b*b) + ((c*c*c + c*c*c) + (c*c*c + c*c*c))
      + cu_pol (b*c+b*c) a
```

### [cu_window](ReturnCubicLineDiscriminant.lean#L24)

Theorem

```lean
theorem cu_window (s : Total F) {a z d : F}
    (down : pos (d+d+d + -(a*a + a*z + z*z))) : pos (d+d+d+d + -(a*a))
```

### [cu_dominance](ReturnCubicLineDiscriminant.lean#L47)

Theorem

```lean
theorem cu_dominance (s : Total F) {u d a : F}
    (gap : pos (u*u + -((d+d+d+d)*d*d)))
    (bound : pos (d+d+d+d + -(a*a))) :
    pos (u*u + -(cu_pol d a * cu_pol d a))
```

### [cu_discriminant](ReturnCubicLineDiscriminant.lean#L58)

Theorem

```lean
theorem cu_discriminant (b c : F) :
    let d := b*c+b*c
    let u := (b*b*b + b*b*b) + ((c*c*c + c*c*c) + (c*c*c + c*c*c))
    pos (u*u + -((d+d+d+d)*d*d))
```

### [cu_increase](ReturnCubicLineDiscriminant.lean#L75)

Theorem

```lean
theorem cu_increase (s : Total F) {u d a : F}
    (gap : pos (u*u + -((d+d+d+d)*d*d)))
    (start : pos (u + cu_pol d a)) (ne : u + cu_pol d a ≠ Base.zero) :
    pos (u + cu_pol d (Base.one+a))
```

## ReturnCubicLineCone

### [cu_norm_one](ReturnCubicLineCone.lean#L15)

Theorem

```lean
theorem cu_norm_one : cu_norm (cu_scalar (Base.one : F)) = Base.one
```

### [cu_norm_next](ReturnCubicLineCone.lean#L18)

Theorem

```lean
theorem cu_norm_next (s : Total F) (h : cb_missing F) (x : F × F × F)
    (p : pos (cu_norm x)) : pos (cu_norm (cu_plus (cu_scalar Base.one) x))
```

### [cu_norm_positive_mul](ReturnCubicLineCone.lean#L30)

Theorem

```lean
theorem cu_norm_positive_mul (s : Total F) {x y : F × F × F}
    (p : pos (cu_norm x)) (q : pos (cu_norm y)) : pos (cu_norm (cu_mul x y))
```

### [cu_norm_add](ReturnCubicLineCone.lean#L36)

Theorem

```lean
theorem cu_norm_add (s : Total F) (h : cb_missing F) (x y : F × F × F)
    (p : pos (cu_norm x)) (q : pos (cu_norm y)) : pos (cu_norm (cu_plus x y))
```

### [cu_norm_cancel](ReturnCubicLineCone.lean#L55)

Theorem

```lean
theorem cu_norm_cancel (h : cb_missing F) (x y : F × F × F) (p : pos (cu_norm x))
    (q : pos (cu_norm y)) (eq : cu_plus x y = cu_scalar Base.zero) :
    x = cu_scalar Base.zero
```

### [cu_base](ReturnCubicLineCone.lean#L65)

Definition

```lean
def cu_base (s : Total F) (h : cb_missing F) : Base (F × F × F) where
  zero := cu_scalar Base.zero
  one := cu_scalar Base.one
  add := cu_plus
  mul := cu_mul
  neg := cu_neg
  inv := cu_inv
  add_assoc := cu_add_assoc
  add_comm := cu_add_comm
  add_zero := cu_add_zero
  add_neg := cu_add_neg
  mul_assoc := cu_mul_assoc
  mul_comm := cu_mul_comm
  mul_one := cu_mul_one
  mul_add := cu_mul_add
  mul_inv := cu_mul_inv h
  inv_zero := cu_inv_zero
  one_ne_zero := cu_one_ne_zero
  dec := inferInstanceAs (DecidableEq (F × F × F))
  pos x := pos (cu_norm x)
  pos_square x := by rw [cu_norm_mul]; exact pos_square _
  pos_add := cu_norm_add s h
  pos_cancel := cu_norm_cancel h
```

### [cu_total](ReturnCubicLineCone.lean#L89)

Definition

```lean
def cu_total (s : Total F) (h : cb_missing F) :
    @Total (F × F × F) (cu_base s h) :=
  letI := cu_base s h
  {
  dec x := s.dec (cu_norm x)
  total x := by
    change pos (cu_norm x) ∨ pos (cu_norm (cu_neg x))
    rw [cu_norm_neg]
    exact s.total _
  mul := fun p q => cu_norm_positive_mul s p q }
```

## ReturnCubicLineBound

### [cu_above](ReturnCubicLineBound.lean#L15)

Theorem

```lean
theorem cu_above (s : Total F) (r u v : F)
    (p : pos (r + -(Base.one + u*u + v*v))) :
    pos (u + (r*r*r + v*r))
```

### [cu_numeral](ReturnCubicLineBound.lean#L38)

Theorem

```lean
theorem cu_numeral (s : Total F) (h : cb_missing F) (n : Nat) :
    @numeral (F × F × F) (cu_base s h) n = cu_scalar (numeral F n)
```

### [cu_bounded](ReturnCubicLineBound.lean#L48)

Theorem

```lean
theorem cu_bounded (s : Total F) (h : cb_missing F) (bnd : Bounded F) :
    @Bounded (F × F × F) (cu_base s h)
```

## ReturnCubicLineQuarticInt

### [cu_nat](ReturnCubicLineQuarticInt.lean#L12)

Definition

```lean
def cu_nat (n : Nat) : Rational.Q := frac n 0 1 Nat.zero_lt_one
```

### [cu_nat_zero](ReturnCubicLineQuarticInt.lean#L14)

Theorem

```lean
theorem cu_nat_zero : cu_nat 0 = Base.zero
```

### [cu_nat_add](ReturnCubicLineQuarticInt.lean#L16)

Theorem

```lean
theorem cu_nat_add (a b : Nat) : cu_nat (a+b) = cu_nat a + cu_nat b
```

### [cu_nat_mul](ReturnCubicLineQuarticInt.lean#L27)

Theorem

```lean
theorem cu_nat_mul (a b : Nat) : cu_nat (a*b) = cu_nat a * cu_nat b
```

### [cu_nat_nz](ReturnCubicLineQuarticInt.lean#L30)

Theorem

```lean
theorem cu_nat_nz {n : Nat} (hn : 0 < n) : cu_nat n ≠ Base.zero
```

### [cu_sub_fraction](ReturnCubicLineQuarticInt.lean#L37)

Theorem

```lean
theorem cu_sub_fraction (a b : Nat) :
    cu_nat a + -cu_nat b = frac a b 1 Nat.zero_lt_one
```

### [cu_int](ReturnCubicLineQuarticInt.lean#L50)

Definition

```lean
def cu_int (z : Rational.Q) : Prop := ∃ a b : Nat, z = cu_nat a + -cu_nat b
```

### [cu_int_nat](ReturnCubicLineQuarticInt.lean#L52)

Theorem

```lean
theorem cu_int_nat (a : Nat) : cu_int (cu_nat a)
```

### [cu_int_neg](ReturnCubicLineQuarticInt.lean#L55)

Theorem

```lean
theorem cu_int_neg {x : Rational.Q} (h : cu_int x) : cu_int (-x)
```

### [cu_int_add](ReturnCubicLineQuarticInt.lean#L59)

Theorem

```lean
theorem cu_int_add {x y : Rational.Q} (h : cu_int x) (g : cu_int y) : cu_int (x+y)
```

### [cu_int_mul](ReturnCubicLineQuarticInt.lean#L64)

Theorem

```lean
theorem cu_int_mul {x y : Rational.Q} (h : cu_int x) (g : cu_int y) : cu_int (x*y)
```

### [cu_sign](ReturnCubicLineQuarticInt.lean#L71)

Theorem

```lean
theorem cu_sign {x : Rational.Q} (h : cu_int x) :
    ∃ k : Nat, x = cu_nat k ∨ x = -cu_nat k
```

### [cu_den](ReturnCubicLineQuarticInt.lean#L86)

Definition

```lean
def cu_den (x : Rational.Q) : Nat := (unpack x).den
```

### [cu_den_pos](ReturnCubicLineQuarticInt.lean#L88)

Theorem

```lean
theorem cu_den_pos (x : Rational.Q) : 0 < cu_den x
```

### [cu_clear](ReturnCubicLineQuarticInt.lean#L90)

Theorem

```lean
theorem cu_clear (x : Rational.Q) : cu_int (cu_nat (cu_den x)*x)
```

### [cu_division](ReturnCubicLineQuarticInt.lean#L103)

Theorem

```lean
theorem cu_division (a n : Nat) (hn : 0 < n) : ∃ q r : Nat, r < n ∧ a = n*q + r
```

### [cu_remainder](ReturnCubicLineQuarticInt.lean#L117)

Theorem

```lean
theorem cu_remainder (x : Rational.Q) (h : cu_int x) (n : Nat) (hn : 0 < n) :
    ∃ k : Rational.Q, ∃ r : Nat, cu_int k ∧ r < n ∧ x = cu_nat n*k + cu_nat r
```

## ReturnCubicLineQuarticDescent

### [cu_common](ReturnCubicLineQuarticDescent.lean#L11)

Definition

```lean
def cu_common (a b c : Rational.Q) : Nat := cu_den a * cu_den b * cu_den c
```

### [cu_common_pos](ReturnCubicLineQuarticDescent.lean#L13)

Theorem

```lean
theorem cu_common_pos (a b c : Rational.Q) : 0 < cu_common a b c
```

### [cu_common_clear](ReturnCubicLineQuarticDescent.lean#L16)

Theorem

```lean
theorem cu_common_clear (a b c : Rational.Q) :
    let d := cu_nat (cu_common a b c)
    cu_int (d*a) ∧ cu_int (d*b) ∧ cu_int (d*c)
```

### [cu_lattice](ReturnCubicLineQuarticDescent.lean#L32)

Definition

```lean
def cu_lattice (x d : Rational.Q) : Prop :=
  cu_int d ∧ cu_int (d*x) ∧ cu_int (d*x*x) ∧ cu_int (d*x*x*x)
```

### [cu_start](ReturnCubicLineQuarticDescent.lean#L35)

Theorem

```lean
theorem cu_start (x : Rational.Q) :
    cu_lattice x (cu_nat (cu_common x (x*x) (x*x*x)))
```

### [cu_shift](ReturnCubicLineQuarticDescent.lean#L42)

Theorem

```lean
theorem cu_shift {x d a b c : Rational.Q}
    (h : cu_lattice x d) (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) : cu_lattice x (d*x)
```

### [cu_reduce](ReturnCubicLineQuarticDescent.lean#L55)

Theorem

```lean
theorem cu_reduce {x d e k : Rational.Q} (hd : cu_lattice x d)
    (he : cu_lattice x e) (hk : cu_int k) : cu_lattice x (e + -(d*k))
```

### [cu_integral_root](ReturnCubicLineQuarticDescent.lean#L70)

Theorem

```lean
theorem cu_integral_root {x a b c : Rational.Q}
    (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) : cu_int x
```

## ReturnCubicLineQuarticBound

### [cu_size](ReturnCubicLineQuarticBound.lean#L12)

Definition

```lean
def cu_size (x : Rational.Q) : Nat := (unpack x).num.a + (unpack x).num.b
```

### [cu_size_bound](ReturnCubicLineQuarticBound.lean#L14)

Theorem

```lean
theorem cu_size_bound (x : Rational.Q) (k : Nat)
    (h : x = cu_nat k ∨ x = -cu_nat k) : k ≤ cu_size x
```

### [cu_divisor_bound](ReturnCubicLineQuarticBound.lean#L37)

Theorem

```lean
theorem cu_divisor_bound {x y z : Rational.Q} {k : Nat}
    (hx : x = cu_nat k ∨ x = -cu_nat k) (hy : cu_int y)
    (nz : z ≠ Base.zero) (eq : x*y = z) : k ≤ cu_size z
```

### [cu_integral_bound](ReturnCubicLineQuarticBound.lean#L59)

Theorem

```lean
theorem cu_integral_bound {x a b c : Rational.Q}
    (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) :
    ∃ k : Nat, k ≤ cu_size a + cu_size b + cu_size c ∧
      (x = cu_nat k ∨ x = -cu_nat k)
```

### [cu_grid_cover](ReturnCubicLineQuarticBound.lean#L102)

Theorem

```lean
theorem cu_grid_cover {x : Rational.Q} {m k : Nat} (le : k ≤ m)
    (h : x = cu_nat k ∨ x = -cu_nat k) :
    ∃ i, i ≤ m + m ∧ cu_nat i + -cu_nat m = x
```

## ReturnCubicLineQuartic

### [cu_scaled_equation](ReturnCubicLineQuartic.lean#L12)

Theorem

```lean
theorem cu_scaled_equation (A B C s d : Rational.Q)
    (eq : s*s*s*s + A*(s*s) + B*s + C = Base.zero) :
    d*s*(d*s)*(d*s)*(d*s) + d*A*d*(d*s*(d*s)) + d*B*d*d*(d*s) + d*C*d*d*d = Base.zero
```

### [cu_candidates](ReturnCubicLineQuartic.lean#L21)

Definition

```lean
def cu_candidates (A B C : Rational.Q) : Nat × (Nat → Rational.Q) :=
  let d := cu_nat (cu_common A B C)
  let m := cu_size (d*A*d) + cu_size (d*B*d*d) + cu_size (d*C*d*d*d)
  (m+m,fun i => Base.inv d * (cu_nat i + -cu_nat m))
```

### [cu_candidates_cover](ReturnCubicLineQuartic.lean#L26)

Theorem

```lean
theorem cu_candidates_cover (A B C s : Rational.Q)
    (eq : s*s*s*s + A*(s*s) + B*s + C = Base.zero) :
    ∃ i, i ≤ (cu_candidates A B C).1 ∧ (cu_candidates A B C).2 i = s
```

## ReturnCubicLineRootIdentity

### [cu_root_trace](ReturnCubicLineRootIdentity.lean#L14)

Definition

```lean
def cu_root_trace (x : F × F × F) : F := (Base.one+Base.one+Base.one)*x.1
```

### [cu_root_second](ReturnCubicLineRootIdentity.lean#L16)

Definition

```lean
def cu_root_second (x : F × F × F) : F := (Base.one+Base.one+Base.one)*(cu_adj x).1
```

### [cu_root_trace_square](ReturnCubicLineRootIdentity.lean#L18)

Theorem

```lean
theorem cu_root_trace_square (y : F × F × F) :
    cu_root_trace (cu_mul y y) =
      cu_root_trace y * cu_root_trace y + -(cu_root_second y + cu_root_second y)
```

### [cu_root_second_square](ReturnCubicLineRootIdentity.lean#L24)

Theorem

```lean
theorem cu_root_second_square (y : F × F × F) :
    cu_root_second (cu_mul y y) =
      cu_root_second y * cu_root_second y +
        -(cu_root_trace y * cu_norm y + cu_root_trace y * cu_norm y)
```

### [cu_root_t](ReturnCubicLineRootIdentity.lean#L33)

Definition

```lean
def cu_root_t (x : F × F × F) (s : F) : F :=
  Quadratic.half (s*s + -cu_root_trace x)
```

### [cu_root_t_sq](ReturnCubicLineRootIdentity.lean#L36)

Theorem

```lean
theorem cu_root_t_sq (y : F × F × F) :
    cu_root_t (cu_mul y y) (cu_root_trace y) = cu_root_second y
```

### [cu_root_num](ReturnCubicLineRootIdentity.lean#L44)

Definition

```lean
def cu_root_num (x : F × F × F) (n s : F) : F × F × F :=
  cu_plus (cu_mul (cu_scalar s) x) (cu_scalar n)
```

### [cu_root_den](ReturnCubicLineRootIdentity.lean#L47)

Definition

```lean
def cu_root_den (x : F × F × F) (s : F) : F × F × F :=
  cu_plus x (cu_scalar (cu_root_t x s))
```

### [cu_root_characteristic](ReturnCubicLineRootIdentity.lean#L50)

Theorem

```lean
theorem cu_root_characteristic (y : F × F × F) :
    cu_root_num (cu_mul y y) (cu_norm y) (cu_root_trace y) =
      cu_mul y (cu_root_den (cu_mul y y) (cu_root_trace y))
```

### [cu_root_a](ReturnCubicLineRootIdentity.lean#L64)

Definition

```lean
def cu_root_a (u : F) : F := -(u+u)
```

### [cu_root_b](ReturnCubicLineRootIdentity.lean#L66)

Definition

```lean
def cu_root_b (n : F) : F := -((Base.one+Base.one)*(Base.one+Base.one)*(Base.one+Base.one)*n)
```

### [cu_root_c](ReturnCubicLineRootIdentity.lean#L68)

Definition

```lean
def cu_root_c (u v : F) : F := u*u + -((Base.one+Base.one)*(Base.one+Base.one)*v)
```

### [cu_root_polynomial](ReturnCubicLineRootIdentity.lean#L71)

Theorem

```lean
theorem cu_root_polynomial (u v s t n : F) (hu : u = s*s + -(t+t))
    (hv : v = t*t + -(s*n + s*n)) :
    s*s*s*s + cu_root_a u * (s*s) + cu_root_b n * s + cu_root_c u v = Base.zero
```

### [cu_root_quartic](ReturnCubicLineRootIdentity.lean#L77)

Theorem

```lean
theorem cu_root_quartic (y : F × F × F) :
    let x := cu_mul y y
    let s := cu_root_trace y
    let u := cu_root_trace x
    let v := cu_root_second x
    s*s*s*s + cu_root_a u * (s*s) + cu_root_b (cu_norm y) * s + cu_root_c u v = Base.zero
```

## ReturnCubicLineRootScan

### [cu_root_scan](ReturnCubicLineRootScan.lean#L16)

Definition

```lean
def cu_root_scan (P : Nat → Prop) (test : ∀ i, Decidable (P i)) :
    (m : Nat) → {i : Nat // P i} ⊕ PLift (∀ i, i ≤ m → ¬ P i) :=
  Nat.rec (motive := fun m => {i : Nat // P i} ⊕ PLift (∀ i, i ≤ m → ¬ P i))
    (match test 0 with
    | .isTrue ok => .inl ⟨0,ok⟩
    | .isFalse bad => .inr ⟨fun _ hi => (Nat.eq_zero_of_le_zero hi).symm ▸ bad⟩)
    (fun m prev =>
      match test (m+1) with
      | .isTrue ok => .inl ⟨m+1,ok⟩
      | .isFalse bad =>
        match prev with
        | .inl witness => .inl witness
        | .inr old => .inr ⟨fun i hi => (Nat.lt_or_eq_of_le hi).elim
          (fun lt => old.down i (Nat.le_of_lt_succ lt))
          (fun eq => eq.symm ▸ bad)⟩)
```

### [cu_root_equal](ReturnCubicLineRootScan.lean#L33)

Definition

```lean
def cu_root_equal (x y : F × F × F) : Decidable (x = y) :=
  match Base.dec x.1 y.1 with
  | .isFalse h => .isFalse (fun e => h (congrArg Prod.fst e))
  | .isTrue a =>
    match Base.dec x.2.1 y.2.1 with
    | .isFalse h => .isFalse (fun e => h (congrArg (fun z => z.2.1) e))
    | .isTrue b =>
      match Base.dec x.2.2 y.2.2 with
      | .isFalse h => .isFalse (fun e => h (congrArg (fun z => z.2.2) e))
      | .isTrue c => .isTrue (Prod.ext a (Prod.ext b c))
```

### [cu_root_cover](ReturnCubicLineRootScan.lean#L45)

Definition

```lean
def cu_root_cover (c : F → F → F → Nat × (Nat → F)) : Prop :=
  ∀ A B C s, s*s*s*s + A*(s*s) + B*s + C = Base.zero →
    ∃ i, i ≤ (c A B C).1 ∧ (c A B C).2 i = s
```

## ReturnCubicLineRootTrial

### [cu_root_scalar](ReturnCubicLineRootTrial.lean#L16)

Theorem

```lean
theorem cu_root_scalar (a n : F) (h : n*n = a*a*a) :
    (n*Base.inv a)*(n*Base.inv a) = a
```

### [cu_root_is_scalar](ReturnCubicLineRootTrial.lean#L27)

Theorem

```lean
theorem cu_root_is_scalar (x : F × F × F) (s : F)
    (z : cu_root_den x s = cu_scalar Base.zero) : x = cu_scalar x.1
```

### [cu_root_trial](ReturnCubicLineRootTrial.lean#L36)

Definition

```lean
def cu_root_trial (x : F × F × F) (n s : F) : F × F × F :=
  if cu_root_den x s = cu_scalar Base.zero then
    cu_scalar (n*Base.inv x.1)
  else
    cu_mul (cu_root_num x n s) (cu_inv (cu_root_den x s))
```

### [cu_root_recover](ReturnCubicLineRootTrial.lean#L42)

Theorem

```lean
theorem cu_root_recover (h : cb_missing F) (y : F × F × F) :
    let x := cu_mul y y
    let z := cu_root_trial x (cu_norm y) (cu_root_trace y)
    cu_mul z z = x
```

### [cu_root_neg_square](ReturnCubicLineRootTrial.lean#L63)

Theorem

```lean
theorem cu_root_neg_square (y : F × F × F) :
    cu_mul (cu_neg y) (cu_neg y) = cu_mul y y
```

### [cu_root_sign](ReturnCubicLineRootTrial.lean#L69)

Theorem

```lean
theorem cu_root_sign (x y : F × F × F) (n : F)
    (hy : cu_mul y y = x) (hn : n*n = cu_norm x) :
    ∃ z, cu_mul z z = x ∧ cu_norm z = n
```

## ReturnCubicLineRoot

### [cu_root_list](ReturnCubicLineRoot.lean#L16)

Definition

```lean
def cu_root_list (c : F → F → F → Nat × (Nat → F)) (x : F × F × F) (n : F) :
    Nat × (Nat → F × F × F) :=
  let u := cu_root_trace x
  let v := cu_root_second x
  let q := c (cu_root_a u) (cu_root_b n) (cu_root_c u v)
  (q.1,fun i => cu_root_trial x n (q.2 i))
```

### [cu_root_member](ReturnCubicLineRoot.lean#L25)

Theorem

```lean
theorem cu_root_member (h : cb_missing F) (c : F → F → F → Nat × (Nat → F))
    (hc : cu_root_cover c) (x : F × F × F) (n : F) (hn : n*n = cu_norm x)
    (y : F × F × F) (hy : cu_mul y y = x) :
    ∃ i, i ≤ (cu_root_list c x n).1 ∧
      cu_mul ((cu_root_list c x n).2 i) ((cu_root_list c x n).2 i) = x
```

### [cu_root_fast](ReturnCubicLineRoot.lean#L38)

Theorem

```lean
theorem cu_root_fast (x : F × F × F) (n : F) (hn : n*n = cu_norm x)
    (sc : x = cu_scalar x.1) :
    cu_mul (cu_scalar (n*Base.inv x.1)) (cu_scalar (n*Base.inv x.1)) = x
```

### [cu_root_find](ReturnCubicLineRoot.lean#L47)

Definition

```lean
def cu_root_find [Roots F] (h : cb_missing F) (c : F → F → F → Nat × (Nat → F))
    (hc : cu_root_cover c) (x : F × F × F) :
    {y : F × F × F // cu_mul y y = x} ⊕ PLift (∀ y, cu_mul y y ≠ x) :=
  match Roots.find (cu_norm x) with
  | .inr bad => .inr ⟨fun y hy => bad.down (cu_norm y)
      ((cu_norm_mul y y).symm.trans (congrArg cu_norm hy))⟩
  | .inl ⟨n,hn⟩ =>
    match cu_root_equal x (cu_scalar x.1) with
    | .isTrue sc => .inl ⟨_,cu_root_fast x n hn sc⟩
    | .isFalse _ =>
      let q := cu_root_list c x n
      match cu_root_scan (fun i => cu_mul (q.2 i) (q.2 i) = x)
          (fun _ => cu_root_equal _ _) q.1 with
      | .inl ⟨i,hi⟩ => .inl ⟨q.2 i,hi⟩
      | .inr fail => .inr ⟨fun y hy =>
          (cu_root_member h c hc x n hn y hy).elim
            (fun i hi => fail.down i hi.1 hi.2)⟩
```

## ReturnCubicLineTower

### [cu_levels](ReturnCubicLineTower.lean#L14)

Definition

```lean
def cu_levels (A : Floor) : Nat → Reader :=
  Nat.rec (motive := fun _ => Reader) ⟨A,fun k => A.L.listing.decode (split k).2⟩
    (fun n S => Concise.FieldModel.Ordered.next S n (both S.A (S.get n)))
```

### [cu_stageStep](ReturnCubicLineTower.lean#L18)

Definition

```lean
def cu_stageStep (A : Floor) (n : Nat) :=
  both (cu_levels A n).A ((cu_levels A n).get n)
```

### [cu_series](ReturnCubicLineTower.lean#L21)

Definition

```lean
def cu_series (A : Floor) : Tower where
  level n := ⟨(cu_levels A n).A.L,(cu_levels A n).get⟩
  emb n := (cu_stageStep A n).map
  home n := by
    cases n with
    | zero =>
      intro x
      change A.L.listing.decode (split (pair 0 (A.L.listing.encode x))).2 = x
      rw [split_pair]
      exact A.L.listing.back x
    | succ n => exact at_home (cu_levels A n) n (cu_stageStep A n)
  past n := at_past (cu_levels A n) n (cu_stageStep A n)
  adjoin n := (cu_stageStep A n).pyth
```

### [cu_preserve](ReturnCubicLineTower.lean#L36)

Theorem

```lean
theorem cu_preserve (A : Floor) {n m : Nat} (le : n ≤ m) (a : (cu_series A).At n) :
    ∃ b : (cu_series A).At m,
      (cu_series A).atStage m b = (cu_series A).atStage n a ∧ (Base.pos b ↔ Base.pos a)
```

### [cu_positive_root](ReturnCubicLineTower.lean#L47)

Theorem

```lean
theorem cu_positive_root (A : Floor) (n : Nat) (a : (cu_series A).At n) (h : Base.pos a) :
    ∃ y, (cu_series A).mul y y = (cu_series A).atStage n a
```

### [cu_signs](ReturnCubicLineTower.lean#L62)

Theorem

```lean
theorem cu_signs (A : Floor) (x : (cu_series A).Limit) :
    (∃ y, (cu_series A).mul y y = x) ∨
      (∃ y, (cu_series A).mul y y = (cu_series A).neg x)
```

### [cu_cube_into](ReturnCubicLineTower.lean#L72)

Theorem

```lean
theorem cu_cube_into (A : Floor) (root : ∃ x : A.L.F, x*x*x = Base.one + Base.one) :
    let T := cu_series A
    ∃ x, T.mul (T.mul x x) x = T.add T.one T.one
```

### [cu_closure](ReturnCubicLineTower.lean#L83)

Theorem

```lean
theorem cu_closure (A : Floor) (root : ∃ x : A.L.F, x*x*x = Base.one + Base.one) :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D')
```

## ReturnCubicLineStart

### [cu_floor](ReturnCubicLineStart.lean#L17)

Definition

```lean
def cu_floor : Floor :=
  letI := cu_base rationalTotal cb_rational
  ⟨⟨Rational.Q × Rational.Q × Rational.Q,
    cu_base rationalTotal cb_rational,
    ⟨cu_root_find cb_rational cu_candidates cu_candidates_cover⟩,
    Rational.listing.prod (Rational.listing.prod Rational.listing)⟩,
    cu_total rationalTotal cb_rational,
    cu_bounded rationalTotal cb_rational rationalBounded⟩
```

### [cu_generator](ReturnCubicLineStart.lean#L26)

Theorem

```lean
theorem cu_generator {F : Type} [Base F] :
    let t := ((Base.zero,Base.one,Base.zero) : F × F × F)
    cu_mul (cu_mul t t) t = cu_plus (cu_scalar Base.one) (cu_scalar Base.one)
```

### [cu_seed](ReturnCubicLineStart.lean#L33)

Theorem

```lean
theorem cu_seed : ∃ t : cu_floor.L.F, t*t*t = Base.one + Base.one
```

### [cu_unconditional](ReturnCubicLineStart.lean#L39)

Theorem

```lean
theorem cu_unconditional :
    let T := cu_series cu_floor
    (∃ t, T.mul (T.mul t t) t = T.add T.one T.one) ∧
    ∀ x, (∃ y, T.mul y y = x) ∨ (∃ y, T.mul y y = T.neg x)
```

## ReturnCubicLineCounter

### [cu_examples](ReturnCubicLineCounter.lean#L46)

Theorem

```lean
theorem cu_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D')
```

### [cu_no_single_orbit](ReturnCubicLineCounter.lean#L55)

Theorem

```lean
theorem cu_no_single_orbit :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D)
```

### [cu_no_single_fixed_line](ReturnCubicLineCounter.lean#L65)

Theorem

```lean
theorem cu_no_single_fixed_line :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e f o : X) (E F O : Y), rf_law Q e o → Start Q e f o →
      rf_law R E O → Start R E F O → ∃ T, cx_line Q e f R E F T)
```

## ReturnCubicLineHistory

### [cu_history](ReturnCubicLineHistory.lean#L46)

Definition

```lean
def cu_history (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop) :=
  ReturnsAt K e f o ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
  rf_solution (Links K) e K L ∧ rf_observe (Links K) e K L ∧
  (∃ i, AxialPhase (Links K) e f o i) ∧
  (∀ a, Radial (Links K) e a → ∃ b, Times (Links K) e f b b a) ∧
  (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
  (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧ Expands K K ∧
  (∀ x, S 0 x ↔ x=e) ∧
  (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
  ∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1)) ∧ nx_stage K L (S n) (S (n+1)) ∧
    ro_keep (Links K) (S n) (S (n+1))
```

### [cu_without](ReturnCubicLineHistory.lean#L58)

Theorem

```lean
theorem cu_without :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e
```

### [cu_run](ReturnCubicLineHistory.lean#L70)

Theorem

```lean
theorem cu_run (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w)
    (asym : ∃ x y a b, K x y a ∧ K y x b ∧ a≠b)
    {put : Nat → X} (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    ∃ S, cu_history K (Dual (Links K) e false) e f o S
```

## ReturnCubicLineSecond

### [cu_history_field](ReturnCubicLineSecond.lean#L46)

Theorem

```lean
theorem cu_history_field {B : Type} [Fld B] (real : ∀ a : B, Fld.conj a = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one)
    (l : Listing B) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e
```

### [cu_with](ReturnCubicLineSecond.lean#L69)

Theorem

```lean
theorem cu_with :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e
```

## ReturnCubicLineRange

### [cu_read](ReturnCubicLineRange.lean#L47)

Definition

```lean
def cu_read (K : X → X → X → Prop) (S : Nat → X → Prop) (d : X) :=
  ∃ n x y, S n x ∧ S n y ∧ S n d ∧ K x y d
```

### [cu_observed](ReturnCubicLineRange.lean#L50)

Theorem

```lean
theorem cu_observed (j : cu_history K L e f o S) (d : X) :
    cu_read K S d ↔ ∃ x y, K x y d
```

### [cu_image](ReturnCubicLineRange.lean#L63)

Theorem

```lean
theorem cu_image (j : cu_history K L e f o S) (d : X) :
    cu_read K S d ↔ ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d
```

### [cu_all](ReturnCubicLineRange.lean#L69)

Theorem

```lean
theorem cu_all (j : cu_history K L e f o S) :
    (∀ d, Radial (Links K) e d → cu_read K S d) ↔
    ∀ d, Radial (Links K) e d →
      ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d
```

### [cu_double](ReturnCubicLineRange.lean#L75)

Theorem

```lean
theorem cu_double (j : cu_history K L e f o S) :
    ∃ d, Plus (Links K) e f e e d ∧ cb_constructible (Links K) e f o d ∧
      (∃ m, ∀ n, m ≤ n → S n d) ∧ (cu_read K S d ↔ cb_target K e)
```

## ReturnCubicLineRecord

### [cu_missing_value](ReturnCubicLineRecord.lean#L48)

Theorem

```lean
theorem cu_missing_value :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧
      (∀ x, ∃ m, ∀ n, m ≤ n → S n x) ∧
      ¬ (∀ d, cb_constructible (Links K) e f o d → cu_read K S d)
```

### [cu_joint](ReturnCubicLineRecord.lean#L65)

Theorem

```lean
theorem cu_joint :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O t : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E t ∧
      (∃ m, ∀ n, m ≤ n → S n d) ∧ (∃ m, ∀ n, m ≤ n → A n t) ∧
      (¬ cu_read K S d) ∧ cu_read C A t ∧
      (¬ ∃ T, cx_line (Links K) e f (Links C) E F T) ∧
      (∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D))
```

### [cu_record](ReturnCubicLineRecord.lean#L92)

Theorem

```lean
theorem cu_record (j : cu_history K L e f o S) (n m : Nat) :
    fold_record K n (fold_record L m
      (cu_history K L e f o S ∧
       (∀ d, cu_read K S d ↔ ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d) ∧
       (¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
         (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
         ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
           ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ k P, (fold_record K k P ↔ P) ∧ (fold_record L k P ↔ P))))
```
