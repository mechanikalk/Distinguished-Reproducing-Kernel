# Local declarations

The 202 named theorems and 31 other declarations in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## HamiltonClock

### [hqm_total](HamiltonClock.lean#L38)

Theorem · History and new positive contacts, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ∀ (x : X) (n : Nat),
      ∃ y,
        gr_path
          M x n y
```

### [hqm_count](HamiltonClock.lean#L47)

Theorem · History and new positive contacts, Finite induced subtables, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O u' v' : Y} {n : Nat},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
          (∀ (i j : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R i j → i = j) →
            gr_path
                M x n y →
              F x u' →
                F y v' →
                  ∃ a,
                    Concise.NativeIncidencePlane.Numeral R E I n a ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum R u' a v'
```

### [hqm_clock](HamiltonClock.lean#L72)

Theorem · History and new positive contacts, Finite induced subtables, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M : X → X → Prop} {n m : Nat},
  uc_base
      Q e o M →
    gr_path
        M x n y →
      gr_path
          M x m z →
        (Concise.NativeIncidencePlane.Same Q e y z ↔ n = m) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔ n = m)
```

### [hqm_history](HamiltonClock.lean#L92)

Theorem · History and new positive contacts, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {n m : Nat},
  uc_base
      Q e o M →
    gr_path
        M x n y →
      (gr_past
          Q M x m y ↔
        n ≤ m)
```

### [hqm_grows](HamiltonClock.lean#L102)

Theorem · History and new positive contacts, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ∀ (x : X) (n : Nat),
      have S :=
        gr_past
          Q M x n;
      have T :=
        gr_past
          Q M x (n + 1);
      (∀ (u : X), S u → T u) ∧
        (∀ (K : X → X → X → Prop) (u v w : X),
            S u →
              S v →
                S w →
                  (State.Growth.Seen
                      K T u v w ↔
                    State.Growth.Seen
                      K S u v w)) ∧
          ∃ y,
            gr_path
                M x (n + 1) y ∧
              T y ∧ ¬S y ∧ ∀ (z : X), T z ∧ ¬S z ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

## HamiltonCore

### [H](HamiltonCore.lean#L11)

Structure · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
Type → Type
```

### [hext](HamiltonCore.lean#L19)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} {x y : Concise.Hamilton.H F}, x.a = y.a → x.b = y.b → x.c = y.c → x.d = y.d → x = y
```

### [real](HamiltonCore.lean#L31)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Concise.Hamilton.H F
```

### [add](HamiltonCore.lean#L32)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → Concise.Hamilton.H F → Concise.Hamilton.H F
```

### [neg](HamiltonCore.lean#L33)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → Concise.Hamilton.H F
```

### [star](HamiltonCore.lean#L34)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → Concise.Hamilton.H F
```

### [mul](HamiltonCore.lean#L35)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → Concise.Hamilton.H F → Concise.Hamilton.H F
```

### [length2](HamiltonCore.lean#L40)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → F
```

### [reciprocal](HamiltonCore.lean#L41)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F → Concise.Hamilton.H F
```

### [split](HamiltonCore.lean#L43)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [Concise.ClaudeModel.Fld F] (x y : Concise.Hamilton.H F), x = y ∨ x ≠ y
```

### [one_live](HamiltonCore.lean#L54)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.Hamilton.real 𝟙 ≠ Concise.Hamilton.real 𝟘
```

## HamiltonDivision

### [division](HamiltonDivision.lean#L18)

Def · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} →
  [inst : Concise.ClaudeModel.Fld F] →
    (∀ (a : F), a† = a) →
      (∀ (a : F), (∃ p, p * p = a) ∨ ∃ p, p * p = -a) → Concise.TransverseLab.Skew (Concise.Hamilton.H F)
```

### [tower](HamiltonDivision.lean#L49)

Instance · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
Concise.TransverseLab.Skew (Concise.Hamilton.H Concise.FieldModel.Euclid.Line)
```

### [order_matters](HamiltonDivision.lean#L51)

Theorem · Construction of the quaternion algebra, Growth and failure of the cyclic condition

```lean
∃ i j, Concise.TransverseLab.Skew.mul i j ≠ Concise.TransverseLab.Skew.mul j i
```

### [carrier](HamiltonDivision.lean#L55)

Theorem · Construction of the quaternion algebra

```lean
∃ F s i j, Concise.TransverseLab.Skew.mul i j ≠ Concise.TransverseLab.Skew.mul j i
```

## HamiltonExpansion

### [hqm_expansion](HamiltonExpansion.lean#L40)

Theorem · Growth and failure of the cyclic condition

```lean
∃ X Q e o M,
  cpx_base
      Q e o M ∧
    rg_recur
        Q M ∧
      er_fresh
          Q e M ∧
        (∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
          (∀ (x : X) (n : Nat),
              have S :=
                gr_past
                  Q M x n;
              have T :=
                gr_past
                  Q M x (n + 1);
              (∀ (u : X), S u → T u) ∧
                (∀ (K : X → X → X → Prop) (u v w : X),
                    S u →
                      S v →
                        S w →
                          (State.Growth.Seen
                              K T u v w ↔
                            State.Growth.Seen
                              K S u v w)) ∧
                  ∃ y,
                    gr_path
                        M x (n + 1) y ∧
                      T y ∧
                        ¬S y ∧
                          ∀ (z : X), T z ∧ ¬S z ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
            (∀ (n : Nat),
                ∃ y t,
                  gr_path
                      M o (n + 1) y ∧
                    Concise.NativeIncidencePlane.Radial Q e t ∧
                      Q y t ∧
                        (∀ (z : X),
                            gr_past
                                Q M o n z →
                              ¬Q z t) ∧
                          ∀ (j : Nat) (z : X),
                            gr_path
                                M o j z →
                              (Q z t ↔ j = n + 1)) ∧
              (∃ P J i j t,
                  pmv_pair
                      Q P J ∧
                    P e i ∧ J j e ∧ Q i t ∧ ¬Q j t) ∧
                ¬cpx_datum
                      Q ∧
                  ∀ (a : X) (K L : X → X → X → Prop),
                    ¬rf_solution
                        Q a K L
```

## HamiltonFresh

### [hqm_read_time](HamiltonFresh.lean#L39)

Theorem · History and new positive contacts, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {n : Nat},
  uc_base
      Q e o M →
    gr_path
        M x n y →
      (∀ (j : Nat) (z : X),
          gr_path
              M x j z →
            (sx_quiet
                Q e z ↔
              j = n)) ∨
        ∃ t,
          Concise.NativeIncidencePlane.Radial Q e t ∧
            ∀ (j : Nat) (z : X),
              gr_path
                  M x j z →
                (Q z t ↔ j = n)
```

### [hqm_fresh](HamiltonFresh.lean#L71)

Theorem · History and new positive contacts, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ∀ (n : Nat),
      ∃ y t,
        gr_path
            M o (n + 1) y ∧
          Concise.NativeIncidencePlane.Radial Q e t ∧
            Q y t ∧
              (∀ (z : X),
                  gr_past
                      Q M o n z →
                    ¬Q z t) ∧
                ∀ (j : Nat) (z : X),
                  gr_path
                      M o j z →
                    (Q z t ↔ j = n + 1)
```

## HamiltonInternal

### [hqm_internal](HamiltonInternal.lean#L41)

Theorem · Growth and failure of the cyclic condition

```lean
∃ X Q e o M,
  pmx_base
      Q e o M ∧
    rg_recur
        Q M ∧
      (∃ P J i j t,
          pmv_pair
              Q P J ∧
            P e i ∧ J j e ∧ Q i t ∧ ¬Q j t) ∧
        ¬pmx_datum
              Q ∧
          (∀ (a : X) (K L : X → X → X → Prop),
              ¬rf_solution
                  Q a K L) ∧
            ∃ x y S,
              x 0 = o ∧
                (∀ (n : Nat), M (x n) (x (n + 1))) ∧
                  (∀ (j n : Nat), x j = x n → j = n) ∧
                    (∀ (j n : Nat), y j = y n → j = n) ∧
                      (∀ (j n : Nat), x j ≠ y n) ∧
                        (∀ (j n : Nat), Q (x j) (y n) ↔ j = n + 1) ∧
                          (∀ (n : Nat) (z : X), S n z ↔ ∃ j, j ≤ n ∧ (z = x j ∨ z = y j)) ∧
                            ∀ (n : Nat),
                              (∀ (z : X), S n z → S (n + 1) z) ∧
                                (∀ (z : X), S (n + 1) z ∧ ¬S n z ↔ z = x (n + 1) ∨ z = y (n + 1)) ∧
                                  (∀ (v w : X),
                                      S n v →
                                        S n w → (S (n + 1) v ∧ S (n + 1) w ∧ Q v w ↔ S n v ∧ S n w ∧ Q v w)) ∧
                                    ¬S n (x (n + 1)) ∧ S n (y n) ∧ Q (x (n + 1)) (y n)
```

## HamiltonLaws

### [h_add_assoc](HamiltonLaws.lean#L12)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.Hamilton.H F),
  Concise.Hamilton.add (Concise.Hamilton.add x y) z = Concise.Hamilton.add x (Concise.Hamilton.add y z)
```

### [h_add_comm](HamiltonLaws.lean#L15)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : Concise.Hamilton.H F),
  Concise.Hamilton.add x y = Concise.Hamilton.add y x
```

### [h_add_zero](HamiltonLaws.lean#L18)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.add x (Concise.Hamilton.real 𝟘) = x
```

### [h_add_neg](HamiltonLaws.lean#L21)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.add x (Concise.Hamilton.neg x) = Concise.Hamilton.real 𝟘
```

### [h_one_mul](HamiltonLaws.lean#L24)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.mul (Concise.Hamilton.real 𝟙) x = x
```

### [h_mul_one](HamiltonLaws.lean#L27)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.mul x (Concise.Hamilton.real 𝟙) = x
```

### [h_mul_add](HamiltonLaws.lean#L30)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.Hamilton.H F),
  Concise.Hamilton.mul x (Concise.Hamilton.add y z) =
    Concise.Hamilton.add (Concise.Hamilton.mul x y) (Concise.Hamilton.mul x z)
```

### [h_add_mul](HamiltonLaws.lean#L33)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.Hamilton.H F),
  Concise.Hamilton.mul (Concise.Hamilton.add x y) z =
    Concise.Hamilton.add (Concise.Hamilton.mul x z) (Concise.Hamilton.mul y z)
```

### [h_star_add](HamiltonLaws.lean#L36)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : Concise.Hamilton.H F),
  Concise.Hamilton.star (Concise.Hamilton.add x y) =
    Concise.Hamilton.add (Concise.Hamilton.star x) (Concise.Hamilton.star y)
```

### [h_star_mul](HamiltonLaws.lean#L39)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : Concise.Hamilton.H F),
  Concise.Hamilton.star (Concise.Hamilton.mul x y) =
    Concise.Hamilton.mul (Concise.Hamilton.star y) (Concise.Hamilton.star x)
```

### [h_star_star](HamiltonLaws.lean#L42)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.star (Concise.Hamilton.star x) = x
```

### [h_len_right](HamiltonLaws.lean#L45)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.mul x (Concise.Hamilton.star x) = Concise.Hamilton.real (Concise.Hamilton.length2 x)
```

### [h_len_left](HamiltonLaws.lean#L48)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F),
  Concise.Hamilton.mul (Concise.Hamilton.star x) x = Concise.Hamilton.real (Concise.Hamilton.length2 x)
```

### [h_real_mul](HamiltonLaws.lean#L51)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : F),
  Concise.Hamilton.mul (Concise.Hamilton.real x) (Concise.Hamilton.real y) = Concise.Hamilton.real (x * y)
```

### [h_real_add](HamiltonLaws.lean#L54)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : F),
  Concise.Hamilton.add (Concise.Hamilton.real x) (Concise.Hamilton.real y) = Concise.Hamilton.real (x + y)
```

### [h_real_star](HamiltonLaws.lean#L57)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : F),
  Concise.Hamilton.star (Concise.Hamilton.real x) = Concise.Hamilton.real x
```

### [h_central](HamiltonLaws.lean#L60)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (r : F) (x : Concise.Hamilton.H F),
  Concise.Hamilton.mul (Concise.Hamilton.real r) x = Concise.Hamilton.mul x (Concise.Hamilton.real r)
```

### [h_mul_assoc](HamiltonLaws.lean#L63)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.Hamilton.H F),
  Concise.Hamilton.mul (Concise.Hamilton.mul x y) z = Concise.Hamilton.mul x (Concise.Hamilton.mul y z)
```

## HamiltonNorm

### [sum_pair](HamiltonNorm.lean#L14)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], (∀ (a : F), a† = a) → ∀ (x y : F), ∃ t, t * t = x * x + y * y
```

### [norm_square](HamiltonNorm.lean#L20)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F),
      ∃ t, t * t = Concise.Hamilton.length2 x ∧ (t = 𝟘 → x = Concise.Hamilton.real 𝟘)
```

### [norm_live](HamiltonNorm.lean#L33)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F), x ≠ Concise.Hamilton.real 𝟘 → Concise.Hamilton.length2 x ≠ 𝟘
```

### [h_right](HamiltonNorm.lean#L41)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F),
      x ≠ Concise.Hamilton.real 𝟘 →
        Concise.Hamilton.mul x (Concise.Hamilton.reciprocal x) = Concise.Hamilton.real 𝟙
```

### [h_left](HamiltonNorm.lean#L46)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F),
      x ≠ Concise.Hamilton.real 𝟘 →
        Concise.Hamilton.mul (Concise.Hamilton.reciprocal x) x = Concise.Hamilton.real 𝟙
```

### [inverse_square](HamiltonNorm.lean#L50)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t u : F},
  t * t = u → t ≠ 𝟘 → Concise.ClaudeModel.Fld.inv t * Concise.ClaudeModel.Fld.inv t * u = 𝟙
```

### [h_normalize](HamiltonNorm.lean#L57)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F),
      ∃ q,
        Concise.Hamilton.star q = q ∧
          (∀ (y : Concise.Hamilton.H F), Concise.Hamilton.mul q y = Concise.Hamilton.mul y q) ∧
            Concise.Hamilton.mul (Concise.Hamilton.mul q q)
                (Concise.Hamilton.add (Concise.Hamilton.real 𝟙)
                  (Concise.Hamilton.mul x (Concise.Hamilton.star x))) =
              Concise.Hamilton.real 𝟙
```

### [h_skew](HamiltonNorm.lean#L70)

Theorem · Construction of the quaternion algebra, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) → ∃ x y, Concise.Hamilton.mul x y ≠ Concise.Hamilton.mul y x
```

## HamiltonObstruction

### [hqm_obstruction](HamiltonObstruction.lean#L38)

Theorem · Supporting result

```lean
∃ X Q e o M,
  cpx_base
      Q e o M ∧
    rg_recur
        Q M ∧
      ¬cpx_datum
          Q
```

### [hqm_motion](HamiltonObstruction.lean#L47)

Theorem · Growth and failure of the cyclic condition

```lean
∀ (x : Concise.TransverseLab.Pt (Concise.Hamilton.H Concise.FieldModel.Euclid.Line)),
  ¬Concise.TransverseLab.act Concise.TransverseLab.shift x x
```

### [hqm_unital](HamiltonObstruction.lean#L52)

Theorem · Growth and failure of the cyclic condition

```lean
uc_base
  Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
  (Concise.TransverseLab.act Concise.TransverseLab.shift)
```

### [hqm_no_solution](HamiltonObstruction.lean#L56)

Theorem · Growth and failure of the cyclic condition

```lean
∀ (e : Concise.TransverseLab.Pt (Concise.Hamilton.H Concise.FieldModel.Euclid.Line))
  (K L :
    Concise.TransverseLab.Pt (Concise.Hamilton.H Concise.FieldModel.Euclid.Line) →
      Concise.TransverseLab.Pt (Concise.Hamilton.H Concise.FieldModel.Euclid.Line) →
        Concise.TransverseLab.Pt (Concise.Hamilton.H Concise.FieldModel.Euclid.Line) → Prop),
  ¬rf_solution
      Concise.TransverseLab.Q e K L
```

## HamiltonRoots

### [root_identity](HamiltonRoots.lean#L12)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.Hamilton.H F) {r : F},
  r * r = Concise.Hamilton.length2 x →
    Concise.Hamilton.mul (Concise.Hamilton.add x (Concise.Hamilton.real r))
        (Concise.Hamilton.add x (Concise.Hamilton.real r)) =
      Concise.Hamilton.mul (Concise.Hamilton.real (x.a + r + (x.a + r))) x
```

### [scaled_root](HamiltonRoots.lean#L24)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : Concise.Hamilton.H F} {q d : F},
  Concise.Hamilton.mul y y = Concise.Hamilton.mul (Concise.Hamilton.real d) x →
    q * q * d = 𝟙 →
      Concise.Hamilton.mul (Concise.Hamilton.mul (Concise.Hamilton.real q) y)
          (Concise.Hamilton.mul (Concise.Hamilton.real q) y) =
        x
```

### [root_real](HamiltonRoots.lean#L33)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), (∃ p, p * p = a) ∨ ∃ p, p * p = -a) →
    ∀ (a : F), ∃ y, Concise.Hamilton.mul y y = Concise.Hamilton.real a
```

### [h_roots](HamiltonRoots.lean#L48)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    (∀ (a : F), (∃ p, p * p = a) ∨ ∃ p, p * p = -a) →
      ∀ (x : Concise.Hamilton.H F), ∃ y, Concise.Hamilton.mul y y = x
```

## HamiltonSelect

### [imaginary](HamiltonSelect.lean#L14)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    ∀ (x : Concise.Hamilton.H F),
      ∃ t, Concise.Hamilton.length2 x = x.a * x.a + t * t ∧ (t = 𝟘 → x = Concise.Hamilton.real x.a)
```

### [twice_live](HamiltonSelect.lean#L26)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], (∀ (a : F), a† = a) → ∀ {t : F}, t ≠ 𝟘 → t + t ≠ 𝟘
```

### [normalize_factor](HamiltonSelect.lean#L33)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), (∃ p, p * p = a) ∨ ∃ p, p * p = -a) →
    ∀ {a b t : F}, t ≠ 𝟘 → -(a * b) = t * t → (∃ q, q * q * a = 𝟙) ∨ ∃ q, q * q * b = 𝟙
```

### [choose_norm](HamiltonSelect.lean#L53)

Theorem · Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    (∀ (a : F), (∃ p, p * p = a) ∨ ∃ p, p * p = -a) →
      ∀ {a t n : F}, t ≠ 𝟘 → n * n = a * a + t * t → ∃ r q, r * r = n * n ∧ q * q * (a + r + (a + r)) = 𝟙
```

## HamiltonTables

### [hqm_tables](HamiltonTables.lean#L41)

Theorem · Finite induced subtables, Growth and failure of the cyclic condition

```lean
∀ {Z : Type} [inst : Concise.TransverseLab.Skew Z],
  uc_base
      Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
      (Concise.TransverseLab.act Concise.TransverseLab.shift) →
    ∃ x y S,
      x 0 = Concise.TransverseLab.po ∧
        (∀ (n : Nat), Concise.TransverseLab.act Concise.TransverseLab.shift (x n) (x (n + 1))) ∧
          (∀ (j n : Nat), x j = x n → j = n) ∧
            (∀ (j n : Nat), y j = y n → j = n) ∧
              (∀ (j n : Nat), x j ≠ y n) ∧
                (∀ (j n : Nat), Concise.TransverseLab.Q (x j) (y n) ↔ j = n + 1) ∧
                  (∀ (n : Nat) (z : Concise.TransverseLab.Pt Z), S n z ↔ ∃ j, j ≤ n ∧ (z = x j ∨ z = y j)) ∧
                    ∀ (n : Nat),
                      (∀ (z : Concise.TransverseLab.Pt Z), S n z → S (n + 1) z) ∧
                        (∀ (z : Concise.TransverseLab.Pt Z),
                            S (n + 1) z ∧ ¬S n z ↔ z = x (n + 1) ∨ z = y (n + 1)) ∧
                          (∀ (v w : Concise.TransverseLab.Pt Z),
                              S n v →
                                S n w →
                                  (S (n + 1) v ∧ S (n + 1) w ∧ Concise.TransverseLab.Q v w ↔
                                    S n v ∧ S n w ∧ Concise.TransverseLab.Q v w)) ∧
                            ¬S n (x (n + 1)) ∧ S n (y n) ∧ Concise.TransverseLab.Q (x (n + 1)) (y n)
```

## HamiltonTrial

### [hqm_selection](HamiltonTrial.lean#L44)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {Z : Type} [inst : Concise.TransverseLab.Skew Z],
  pmx_datum
      Concise.TransverseLab.Q ↔
    ∀ (a b : Z), a * b = b * a
```

### [hqm_trial](HamiltonTrial.lean#L50)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
have R := Concise.TransverseLab.Q;
have a := Concise.Hamilton.hi Concise.FieldModel.Euclid.Line;
have b := Concise.Hamilton.hj Concise.FieldModel.Euclid.Line;
have P := Concise.TransverseLab.act (Concise.TransverseLab.sm a);
have i := Concise.TransverseLab.sm a Concise.TransverseLab.pe;
have j := Concise.TransverseLab.sm (Concise.TransverseLab.Skew.conj a) Concise.TransverseLab.pe;
have A := Concise.TransverseLab.act (Concise.TransverseLab.sm b);
have T := fun x y => ∃ z, A z x ∧ P z y;
Concise.TransverseLab.Skew.conj a = -a ∧
  Concise.TransverseLab.Skew.conj b = -b ∧
    a * a = -Concise.TransverseLab.Skew.one ∧
      b * b = -Concise.TransverseLab.Skew.one ∧
        a * Concise.TransverseLab.Skew.conj a = Concise.TransverseLab.Skew.one ∧
          b * Concise.TransverseLab.Skew.conj b = Concise.TransverseLab.Skew.one ∧
            pmv_pair
                R P P ∧
              P Concise.TransverseLab.pe i ∧
                P j Concise.TransverseLab.pe ∧
                  R i j ∧
                    ¬R j j ∧
                      pmv_pair
                          R A A ∧
                        ¬∃ u v t,
                            State.Chain
                                T A Concise.TransverseLab.pe u ∧
                              State.Chain
                                  A T Concise.TransverseLab.pe v ∧
                                R u t ∧ R v t
```

### [hqm_independence](HamiltonTrial.lean#L70)

Theorem · Growth and failure of the cyclic condition

```lean
∃ X Q e o M P A i j,
  pmx_base
      Q e o M ∧
    rg_recur
        Q M ∧
      (∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
        (∀ (n : Nat),
            ∃ y t,
              gr_path
                  M o (n + 1) y ∧
                Concise.NativeIncidencePlane.Radial Q e t ∧
                  Q y t ∧
                    (∀ (z : X),
                        gr_past
                            Q M o n z →
                          ¬Q z t) ∧
                      ∀ (j : Nat) (z : X),
                        gr_path
                            M o j z →
                          (Q z t ↔ j = n + 1)) ∧
          pmv_pair
              Q P P ∧
            P e i ∧
              P j e ∧
                Q i j ∧
                  ¬Q j j ∧
                    pmv_pair
                        Q A A ∧
                      (have T := fun x y => ∃ z, A z x ∧ P z y;
                        ¬∃ u v t,
                            State.Chain
                                T A e u ∧
                              State.Chain
                                  A T e v ∧
                                Q u t ∧ Q v t) ∧
                        ¬pmx_datum
                              Q ∧
                          ∀ (a : X) (K L : X → X → X → Prop),
                            ¬rf_solution
                                Q a K L
```

## HamiltonUnits

### [hi](HamiltonUnits.lean#L13)

Def · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
(F : Type) → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F
```

### [hj](HamiltonUnits.lean#L14)

Def · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
(F : Type) → [Concise.ClaudeModel.Fld F] → Concise.Hamilton.H F
```

### [hi_sign](HamiltonUnits.lean#L16)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.star (Concise.Hamilton.hi F) = Concise.Hamilton.neg (Concise.Hamilton.hi F)
```

### [hi_square](HamiltonUnits.lean#L19)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.mul (Concise.Hamilton.hi F) (Concise.Hamilton.hi F) =
    Concise.Hamilton.neg (Concise.Hamilton.real 𝟙)
```

### [hi_unit](HamiltonUnits.lean#L22)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.mul (Concise.Hamilton.hi F) (Concise.Hamilton.star (Concise.Hamilton.hi F)) =
    Concise.Hamilton.real 𝟙
```

### [hj_sign](HamiltonUnits.lean#L25)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.star (Concise.Hamilton.hj F) = Concise.Hamilton.neg (Concise.Hamilton.hj F)
```

### [hj_square](HamiltonUnits.lean#L28)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.mul (Concise.Hamilton.hj F) (Concise.Hamilton.hj F) =
    Concise.Hamilton.neg (Concise.Hamilton.real 𝟙)
```

### [hj_unit](HamiltonUnits.lean#L31)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.Hamilton.mul (Concise.Hamilton.hj F) (Concise.Hamilton.star (Concise.Hamilton.hj F)) =
    Concise.Hamilton.real 𝟙
```

### [sign](HamiltonUnits.lean#L34)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) → Concise.Hamilton.real 𝟙 ≠ Concise.Hamilton.neg (Concise.Hamilton.real 𝟙)
```

### [hi_hj](HamiltonUnits.lean#L37)

Theorem · Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  (∀ (a : F), a† = a) →
    Concise.Hamilton.mul (Concise.Hamilton.hi F) (Concise.Hamilton.hj F) ≠
      Concise.Hamilton.mul (Concise.Hamilton.hj F) (Concise.Hamilton.hi F)
```

## HistoricalGramLaws

### [quotient](HistoricalGramLaws.lean#L39)

Def · Signed Gram measurements

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X → X → X → X → Prop
```

### [unit_sum](HistoricalGramLaws.lean#L45)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c d t q r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q d →
      Concise.NativeIncidencePlane.Times Q e f t d c →
        Concise.NativeIncidencePlane.Times Q e f q d r →
          (Concise.NativeIncidencePlane.Plus Q e f c r d ↔ Concise.NativeIncidencePlane.Plus Q e f t q e)
```

### [quotient_iff](HistoricalGramLaws.lean#L58)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {s : Bool} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      (HistoricalGram.quotient
          Q e f s x y q t ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e s x y q t)
```

### [incidence](HistoricalGramLaws.lean#L77)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q d →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
        Concise.NativeIncidencePlane.Times Q e f a b c →
          Concise.NativeIncidencePlane.Times Q e f t d c →
            (Concise.NativeIncidencePlane.Origin Q t ↔ Concise.NativeIncidencePlane.Origin Q a)
```

### [fixed_ratio](HistoricalGramLaws.lean#L94)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c d t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ¬Concise.NativeIncidencePlane.Origin Q d →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f d d →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f c c →
            Concise.NativeIncidencePlane.Times Q e f t d c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t
```

### [complement_fixed](HistoricalGramLaws.lean#L103)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t →
      Concise.NativeIncidencePlane.Plus Q e f t q e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q q
```

## HistoricalGramProjection

### [cancel_pole](HistoricalGramProjection.lean#L36)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a d u v q r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q v →
      Concise.NativeIncidencePlane.Times Q e f u v d →
        Concise.NativeIncidencePlane.Times Q e f r v a →
          (Concise.NativeIncidencePlane.Times Q e f q d a ↔ Concise.NativeIncidencePlane.Times Q e f q u r)
```

### [residual_fixed](HistoricalGramProjection.lean#L49)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c u r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f c c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u u →
        Concise.NativeIncidencePlane.Plus Q e f c r u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f r r
```

### [split_norms](HistoricalGramProjection.lean#L64)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s y y v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s y x b →
                ¬Concise.NativeIncidencePlane.Origin Q v →
                  ∃ k l m r c d g,
                    Concise.NativeIncidencePlane.Times Q e f k v a ∧
                      (∀ (z : X), Concise.NativeIncidencePlane.Times Q e f z v a → z = k) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l ∧
                          Concise.NativeIncidencePlane.Times Q e f v l b ∧
                            Concise.NativeIncidencePlane.Times Q e f k b m ∧
                              Concise.NativeIncidencePlane.Times Q e f a l m ∧
                                Concise.NativeIncidencePlane.Plus Q e f m r u ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q
                                      e f m m ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                        Q e f r r ∧
                                      Concise.NativeIncidencePlane.Times Q e f a b c ∧
                                        Concise.NativeIncidencePlane.Times Q e f u v d ∧
                                          Concise.NativeIncidencePlane.Times Q e f m v c ∧
                                            Concise.NativeIncidencePlane.Times Q e f r v g ∧
                                              Concise.NativeIncidencePlane.Plus Q e f c g d ∧
                                                (¬Concise.NativeIncidencePlane.Origin Q u →
                                                  ∀ (q t : X),
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric
                                                        Q e s x y q t ↔
                                                      Concise.NativeIncidencePlane.Times Q e f q u r ∧
                                                        Concise.NativeIncidencePlane.Times Q e f t u m)
```

### [projected_from_datum](HistoricalGramProjection.lean#L102)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop},
  cpx_datum
      Q →
    ∃ e o D Y R G E I O,
      sc_pair
          Q D D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R G ∧
          G e E ∧
            G o O ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I ∧
                    ∀ (s : Bool) (x y : Y),
                      ∃ u v a b,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s x x u ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s y y v ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s x y a ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s y x b ∧
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain R E s x
                                      y ↔
                                    ¬Concise.NativeIncidencePlane.Origin R u ∧
                                      ¬Concise.NativeIncidencePlane.Origin R v) ∧
                                  (¬Concise.NativeIncidencePlane.Origin R v → ∃ k l m, Exists ⋯)
```

## HistoricalGramRecovery

### [entry_unique](HistoricalGramRecovery.lean#L35)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y b → a = b
```

### [pair_domain](HistoricalGramRecovery.lean#L40)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s y y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain Q e s x y ↔
          ¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v)
```

### [gram_formula](HistoricalGramRecovery.lean#L55)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y u v t : X} {s : Bool} {q r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s y y v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s y x b →
              Concise.NativeIncidencePlane.Times Q e f u v d →
                ¬Concise.NativeIncidencePlane.Origin Q d →
                  Concise.NativeIncidencePlane.Times Q e f a b c →
                    Concise.NativeIncidencePlane.Plus Q e f c r d →
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e s x y q t ↔
                        Concise.NativeIncidencePlane.Times Q e f q d r ∧
                          Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [readouts](HistoricalGramRecovery.lean#L74)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {s : Bool} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e s x y q t →
          Concise.NativeIncidencePlane.Plus Q e f q t e ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q q ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t ∧
                (Concise.NativeIncidencePlane.Origin Q t ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y o)
```

### [from_datum](HistoricalGramRecovery.lean#L90)

Theorem · Signed Gram measurements

```lean
∀ {X : Type} {Q : X → X → Prop},
  cpx_datum
      Q →
    ∃ e o D Y R G E I O,
      sc_pair
          Q D D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R G ∧
          G e E ∧
            G o O ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I ∧
                    ∀ (s : Bool) (x y : Y),
                      (∀ (u v : Y),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s x x u →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E s y y v →
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain R E s x y ↔
                                ¬Concise.NativeIncidencePlane.Origin R u ∧
                                  ¬Concise.NativeIncidencePlane.Origin R v)) ∧
                        (∀ (q t : Y),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric R E s x y q t ↔
                              HistoricalGram.quotient
                                R E I s x y q t) ∧
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain R E s x y ↔
                            ∃ q t,
                              HistoricalGram.quotient
                                  R E I s x y q t ∧
                                (∀ (z w : Y),
                                    HistoricalGram.quotient
                                        R E I s x y z w →
                                      z = q ∧ w = t) ∧
                                  Concise.NativeIncidencePlane.Plus R E I q t E ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                        R E I q q ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          R E I t t ∧
                                        (Concise.NativeIncidencePlane.Origin R t ↔
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form R E
                                            s x y O))
```

## ReturnParallelArithmetic

### [pmx_before](ReturnParallelArithmetic.lean#L41)

Theorem · Chart and exact meaning of the cycle

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i j t : X} {M J P : X → X → Prop},
  pmx_base
      Q e o M →
    rg_recur
        Q M →
      pmv_pair
          Q P J →
        P e i →
          J j e →
            Q i t →
              ¬Q j t →
                ∃ D N Y R F E I O n r s,
                  sc_pair
                      Q D D ∧
                    uc_base
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F ∧
                        (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) ∧
                          F e E ∧
                            F o O ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                                  Concise.NativeIncidencePlane.Plus R E I E n O ∧
                                    Concise.NativeIncidencePlane.Times R E I r r n ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          R E I r s ∧
                                        r ≠ s ∧
                                          ((∀ (A B : X → X → Prop),
                                                pmv_pair
                                                    Q A B →
                                                  have T := fun x y => ∃ z, B z x ∧ P z y;
                                                  Exists ⋯) ↔
                                              pmx_datum
                                                Q) ∧
                                            (pmx_datum
                                                  Q ↔
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian
                                                  R E I) ∧
                                              (pmx_datum
                                                    Q ↔
                                                  ∀ {x a y b : Y},
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                        R E I x a →
                                                      Concise.NativeIncidencePlane.Plus R E I x a O →
                                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                            R E I y b →
                                                          Concise.NativeIncidencePlane.Plus R E I y b O →
                                                            State.CommutesAt
                                                              R E I x y) ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.AxisLaws
                                                    R E I O ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.RingLaws
                                                      R E I O ∧
                                                    (∀ (x : Y),
                                                        Concise.NativeIncidencePlane.Radial R E x →
                                                          ∃ t,
                                                            Concise.NativeIncidencePlane.Times R E I t t x) ∧
                                                      ⋯
```

### [pmx_arithmetic](ReturnParallelArithmetic.lean#L82)

Theorem · Scalar recovery

```lean
∀ {X : Type} {Q : X → X → Prop},
  pmx_datum
      Q →
    ∃ e o D Y R F E I O n r s,
      sc_pair
          Q D D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F ∧
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) ∧
            F e E ∧
              F o O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                  Concise.NativeIncidencePlane.Plus R E I E n O ∧
                    Concise.NativeIncidencePlane.Times R E I r r n ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I r s ∧
                        r ≠ s ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I ∧
                            State.AxialPhase
                                R E I O r ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.AxisLaws R E I O ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.RingLaws R E I O ∧
                                  (∀ (x : Y),
                                      Concise.NativeIncidencePlane.Radial R E x →
                                        ∃ t, Concise.NativeIncidencePlane.Times R E I t t x) ∧
                                    (∀ (x : Y),
                                        Concise.NativeIncidencePlane.Radial R E x →
                                          ¬Concise.NativeIncidencePlane.Origin R x →
                                            ∃ y,
                                              Concise.NativeIncidencePlane.Radial R E y ∧
                                                ¬Concise.NativeIncidencePlane.Origin R y ∧
                                                  Concise.NativeIncidencePlane.Inverse R E I x y ∧
                                                    Concise.NativeIncidencePlane.Inverse R E I y x ∧
                                                      ∀ (z : Y),
                                                        Concise.NativeIncidencePlane.Inverse R E I x z ∨
                                                            Concise.NativeIncidencePlane.Inverse R E I z x →
                                                          z = y) ∧
                                      ∀ (x y u : Y),
                                        State.SquareValue
                                            R E I x →
                                          State.SquareValue
                                              R E I y →
                                            ¬Concise.NativeIncidencePlane.Origin R x →
                                              Concise.NativeIncidencePlane.Plus R E I x y u →
                                                ¬Concise.NativeIncidencePlane.Origin R u
```

## ReturnParallelLabDatum

### [pmx_datum](ReturnParallelLabDatum.lean#L38)

Def · Formal datum, Chart and exact meaning of the cycle, Scalar recovery, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [pmx_marked](ReturnParallelLabDatum.lean#L45)

Theorem · Full recovery from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (pmx_base
        Q e o M ∧
      rg_recur
          Q M ∧
        ∃ P J i j t,
          pmv_pair
              Q P J ∧
            P e i ∧ J j e ∧ Q i t ∧ ¬Q j t) ↔
    cpx_base
        Q e o M ∧
      rg_recur
        Q M
```

### [pmx_contact_iff](ReturnParallelLabDatum.lean#L55)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop},
  pmx_datum
      Q ↔
    cpx_datum
      Q
```

### [pmx_exact](ReturnParallelLabDatum.lean#L62)

Theorem · Chart and exact meaning of the cycle

```lean
∀ {X : Type} {Q : X → X → Prop},
  pmx_datum
      Q ↔
    rdr_datum
      Q
```

### [pmx_solution](ReturnParallelLabDatum.lean#L65)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop},
  pmx_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
```

### [pmx_equation](ReturnParallelLabDatum.lean#L68)

Theorem · Supporting result

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (pmx_datum
          Q ∧
        ∃ o M,
          pmx_base
              Q e o M ∧
            rg_recur
                Q M ∧
              ∃ P J i j t,
                pmv_pair
                    Q P J ∧
                  P e i ∧ J j e ∧ Q i t ∧ ¬Q j t) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
```

### [pmx_all](ReturnParallelLabDatum.lean#L82)

Theorem · Full recovery from the datum

```lean
∀ {X : Type} {Q P : X → X → Prop},
  pmx_datum
      Q →
    pmx_map
        Q P →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P
```

## ReturnParallelLabEmpty

### [pmx_fixed](ReturnParallelLabEmpty.lean#L34)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          (∀ (x y : X),
              sx_quiet
                  Q e x →
                sx_quiet
                    Q f x →
                  sx_quiet
                      Q e y →
                    sx_quiet
                        Q f y →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
            (∀ (a : X),
                Concise.NativeIncidencePlane.Radial Q e a →
                  ∃ P R,
                    sc_pair
                        Q P R ∧
                      P e a) →
              ¬¬rb_still
                    Q e
```

### [pmx_empty](ReturnParallelLabEmpty.lean#L73)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          (∀ (x y : X),
              sx_quiet
                  Q e x →
                sx_quiet
                    Q f x →
                  sx_quiet
                      Q e y →
                    sx_quiet
                        Q f y →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
            pj_axis
                Q e o →
              ¬rb_still
                    Q e →
                Concise.NativeIncidencePlane.Origin Q o
```

## ReturnParallelLabRead

### [pmx_base](ReturnParallelLabRead.lean#L37)

Def · Formal datum, Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [pmx_restore](ReturnParallelLabRead.lean#L44)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    pmx_base
      Q e o M
```

### [pmx_project](ReturnParallelLabRead.lean#L56)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y : X} {D V : X → X → Prop},
  pmv_keep
      Q e o D →
    Q x e →
      Q y e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V →
          V x a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              V y b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [pmx_read](ReturnParallelLabRead.lean#L71)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i j t : X} {M J P : X → X → Prop},
  pmx_base
      Q e o M →
    pmv_pair
        Q P J →
      P e i →
        J j e →
          Q i t →
            ¬Q j t →
              cpx_base
                  Q e o M ∧
                ∀ (A : X → X → Prop),
                  pmx_map
                      Q A →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

## ReturnParallelLabReflect

### [pmx_push](ReturnParallelLabReflect.lean#L35)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q D M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    pmx_map
        Q M →
      pmx_map
        Q
        (ir_push
          D M)
```

### [pmx_pair](ReturnParallelLabReflect.lean#L43)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {H J : X → X → Prop},
  pmx_stage
      Q e o →
    sc_pair
        Q H J →
      pmx_map
          Q H ∧
        H o o
```

### [pmx_move](ReturnParallelLabReflect.lean#L51)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o e →
        ∀ (x : X),
          ∃ H,
            pmx_map
                Q H ∧
              H o x
```

### [pmx_spread](ReturnParallelLabReflect.lean#L63)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o o →
        M x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
            ∀ (a b : X),
              M a b →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                  Concise.NativeIncidencePlane.Radial Q a x
```

### [pmx_rigid](ReturnParallelLabReflect.lean#L80)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o o → M e e → M x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [pmx_normal](ReturnParallelLabReflect.lean#L99)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o e →
        pmx_map
            Q P →
          ∃ H,
            pmx_map
                Q H ∧
              ∀ (x y : X),
                State.Chain
                    H P x y →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [pmx_reflect](ReturnParallelLabReflect.lean#L119)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o e →
        pmx_map
            Q P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P
```

## ReturnParallelLabShift

### [pmx_map](ReturnParallelLabShift.lean#L36)

Def · Formal datum, Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pmx_step](ReturnParallelLabShift.lean#L41)

Def · Formal datum, Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [pmx_of](ReturnParallelLabShift.lean#L45)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
    pmx_map
      Q M
```

### [pmx_join](ReturnParallelLabShift.lean#L48)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q M H : X → X → Prop},
  pmx_map
      Q H →
    pmx_map
        Q M →
      pmx_map
        Q
        (State.Chain
          H M)
```

### [pmx_row](ReturnParallelLabShift.lean#L59)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {x y z w : X} {T : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q T →
      T x y →
        T z w →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y w
```

### [pmx_live](ReturnParallelLabShift.lean#L67)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      ¬Concise.NativeIncidencePlane.Origin Q e
```

### [pmx_contact](ReturnParallelLabShift.lean#L74)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        (∃ b, Q b e) ∧
          ∀ (x y : X),
            M x y →
              (Q x e ↔
                sx_quiet
                  Q e y)
```

### [pmx_decide](ReturnParallelLabShift.lean#L88)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        ∀ (y : X),
          (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q y t) ∨
            sx_quiet
              Q e y
```

### [pmx_intersect](ReturnParallelLabShift.lean#L95)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        ¬Concise.NativeIncidencePlane.Origin Q k →
          (∀ (t : X),
              Concise.NativeIncidencePlane.Radial Q k t → ¬Concise.NativeIncidencePlane.Radial Q e t) →
            (∀ (t : X),
                Concise.NativeIncidencePlane.Radial Q k t →
                  ∀ (w : X),
                    Concise.NativeIncidencePlane.Radial Q k w →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q t w) →
              Q z e →
                sx_quiet
                    Q k z →
                  (∀ (y : X),
                      sx_quiet
                          Q e y →
                        sx_quiet
                            Q k y →
                          False) →
                    False
```

### [pmx_common](ReturnParallelLabShift.lean#L121)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e f →
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k →
              Q z e →
                sx_quiet
                    Q k z →
                  (∀ (y : X),
                      sx_quiet
                          Q e y →
                        sx_quiet
                            Q k y →
                          False) →
                    False
```

### [pmx_detect](ReturnParallelLabShift.lean#L143)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x : X} {D M H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧
                  ∃ H J,
                    sc_pair
                        Q H J ∧
                      H e a) →
        pj_axis
            Q e o →
          Concise.NativeIncidencePlane.Origin Q o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D x a →
                sc_pair
                    Q H J →
                  H e a →
                    ∀ (y : X),
                      (∃ b U,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q U ∧
                            U y b ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) ∨
                        sx_quiet
                          Q x y
```

## ReturnParallelLabStage

### [pmx_turns](ReturnParallelLabStage.lean#L34)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        Concise.NativeIncidencePlane.Origin Q o →
          pj_axis
              Q e o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                (∀ (x : X),
                    sx_quiet
                        Q e x →
                      sx_quiet
                          Q f x →
                        Concise.NativeIncidencePlane.Origin Q x) →
                  ∀ (x : X),
                    ∃ y D,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                        D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [pmx_stage](ReturnParallelLabStage.lean#L57)

Def · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [pmx_stage_of](ReturnParallelLabStage.lean#L63)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              pj_axis
                  Q e o →
                ¬rb_still
                      Q e →
                  (∀ (x y u v : X),
                      M x u →
                        M y v →
                          Q x e →
                            Q y e →
                              sx_quiet
                                  Q f u →
                                sx_quiet
                                    Q f v →
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                    (∀ (x y : X),
                        sx_quiet
                            Q e x →
                          sx_quiet
                              Q f x →
                            sx_quiet
                                Q e y →
                              sx_quiet
                                  Q f y →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                      pmx_stage
                        Q e o
```

### [pmx_zero](ReturnParallelLabStage.lean#L106)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  pmx_stage
      Q e o →
    Concise.NativeIncidencePlane.Origin Q x → x = o
```

### [pmx_axis](ReturnParallelLabStage.lean#L110)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  pmx_stage
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      x = o ∨
        ∃ H J,
          sc_pair
              Q H J ∧
            H e x
```

### [pmx_aligned](ReturnParallelLabStage.lean#L117)

Theorem · Chart and exact meaning of the cycle, Scalar recovery, Reflection of equal readings, Equivalence of input tests, Full recovery from the datum, Existence of a solution, Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  pmx_stage
      Q e o →
    pmx_map
        Q M →
      M o o → M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

## ReturnParallelTower

### [pmx_tower](ReturnParallelTower.lean#L39)

Theorem · Full recovery from the datum

```lean
∀ {X : Type} {Q : X → X → Prop},
  pmx_datum
      Q →
    (∀ (P : X → X → Prop),
        pmx_map
            Q P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P) ∧
      ∃ e o M D N,
        have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
        (pmx_base
              Q e o M ∧
            rg_recur
              Q M) ∧
          sc_pair
              Q D D ∧
            uc_process
                P e o N ∧
              ((∀ (x : X), ¬Q x x) ∧ D = Eq ∧ N = M ∨
                  Q e e ∧
                    D =
                        po_neg
                          Q o ∧
                      N =
                        State.Chain
                          (po_neg
                            Q o)
                          M) ∧
                (∀ (x y z : X),
                    N x y →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
                  (∀ (x : X) (n : Nat),
                      ∃ i y t,
                        (i = n + 1 ∨ i = n + 2) ∧
                          gr_path
                              N x i y ∧
                            Concise.NativeIncidencePlane.Radial P e t ∧
                              P y t ∧
                                (∀ (z : X),
                                    gr_past
                                        P N x n z →
                                      ¬P z t) ∧
                                  ∀ (j : Nat) (z : X),
                                    gr_path
                                        N x j z →
                                      (P z t ↔ j = i)) ∧
                    have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
                    have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
                    e ≠ o ∧
                      (∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o) ∧
                        rf_solution
                            Q e K L ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
                              (State.Links
                                K) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                                (po_flip
                                  P o)
                                (State.Links
                                  L) ∧
                              (pmx_base
                                    (State.Links
                                      K)
                                    e o N ∧
                                  rg_recur
                                    (State.Links
                                      K)
                                    N) ∧
                                (pmx_base
                                      (State.Links
                                        L)
                                      e o
                                      (State.Chain
                                        (po_neg
                                          P o)
                                        N) ∧
                                    rg_recur
                                      (State.Links
                                        L)
                                      (State.Chain
                                        (po_neg
                                          P o)
                                        N)) ∧
                                  (∀ (x : X),
                                      ¬State.Links
                                          K x x) ∧
                                    State.Links
                                        L e e ∧
                                      (∀ (x y z : X),
                                          N x y →
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                                (State.Links
                                                  K)
                                                e x z →
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                (State.Links
                                                  K)
                                                y z) ∧
                                        (∀ (x y z : X),
                                            State.Chain
                                                (po_neg
                                                  P o)
                                                N x y →
                                              State.Chain
                                                  (po_neg
                                                    P o)
                                                  N y z →
                                                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                  (State.Links
                                                    L)
                                                  x z) ∧
                                          (∀ (n : Nat),
                                              (∀ (z : X),
                                                  gr_past
                                                      P N o n z →
                                                    gr_past
                                                      P N o (n + 1) z) ∧
                                                ∃ y u v a b,
                                                  gr_path
                                                      N o (n + 1) y ∧
                                                    gr_past
                                                        P N o (n + 1) y ∧
                                                      ¬gr_past
                                                            P N o n y ∧
                                                        po_neg
                                                            P o u a ∧
                                                          ⋯) ∧
                                            (∀ (x y : X), (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ
                                                    L)
                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ
                                                    K) ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS
                                                      L)
                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS
                                                      K) ∧
                                                  pmx_datum
                                                      (State.Links
                                                        K) ∧
                                                    pmx_datum
                                                        (State.Links
                                                          L) ∧
                                                      (∀ (n m : Nat),
                                                          fold_record
                                                            K n
                                                            (fold_record
                                                              L m
                                                              (pmx_datum
                                                                  Q ∧
                                                                (pmx_base
                                                                      Q e o M ∧
                                                                    rg_recur
                                                                      Q M) ∧
                                                                  (pmx_base
                                                                        (State.Links
                                                                          K)
                                                                        e o N ∧
                                                                      rg_recur
                                                                        (State.Links
                                                                          K)
                                                                        N) ∧
                                                                    (pmx_base
                                                                          (State.Links
                                                                            L)
                                                                          e o
                                                                          (State.Chain
                                                                            (po_neg
                                                                              P o)
                                                                            N) ∧
                                                                        rg_recur
                                                                          (State.Links
                                                                            L)
                                                                          (State.Chain
                                                                            (po_neg
                                                                              P o)
                                                                            N)) ∧
                                                                      rf_solution
                                                                        Q e K L))) ∧
                                                        ∃ Y R G E F, ⋯
```

### [pmx_membership](ReturnParallelTower.lean#L96)

Theorem · Supporting result

```lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  ((∀ (e : X) (K L : X → X → X → Prop),
        rf_solution
            Q e K L →
          fold_record
            K n
            (fold_record
              L m P)) ↔
      pmx_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      pmx_datum
          Q ∧
        P)
```

### [pmx_inhabited](ReturnParallelTower.lean#L106)

Theorem · Existence of a solution

```lean
∃ X Q e o K L,
  pmx_datum
      Q ∧
    rf_solution
        Q e K L ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        (∀ (x : X),
            (∃ A B,
                rf_solution
                  Q x A B) ↔
              State.DistinctAxis
                  Q x ∧
                L x x o) ∧
          ∀ (P : Prop) (n m : Nat),
            fold_record
                K n
                (fold_record
                  L m P) ↔
              P
```

## ReturnTransverseLabAlgebra

### [addA](ReturnTransverseLabAlgebra.lean#L17)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c : F), a + b + c = a + (b + c)
```

### [addC](ReturnTransverseLabAlgebra.lean#L18)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F), a + b = b + a
```

### [add0](ReturnTransverseLabAlgebra.lean#L19)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), a + Concise.TransverseLab.Skew.zero = a
```

### [addN](ReturnTransverseLabAlgebra.lean#L20)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), a + -a = Concise.TransverseLab.Skew.zero
```

### [mulA](ReturnTransverseLabAlgebra.lean#L21)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c : F), a * b * c = a * (b * c)
```

### [mul1](ReturnTransverseLabAlgebra.lean#L22)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), a * Concise.TransverseLab.Skew.one = a
```

### [mulD](ReturnTransverseLabAlgebra.lean#L23)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c : F), a * (b + c) = a * b + a * c
```

### [mulI](ReturnTransverseLabAlgebra.lean#L24)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero → a * Concise.TransverseLab.Skew.inv a = Concise.TransverseLab.Skew.one
```

### [cjA](ReturnTransverseLabAlgebra.lean#L25)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F),
  Concise.TransverseLab.Skew.conj (a + b) =
    Concise.TransverseLab.Skew.conj a + Concise.TransverseLab.Skew.conj b
```

### [cjM](ReturnTransverseLabAlgebra.lean#L26)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F),
  Concise.TransverseLab.Skew.conj (a * b) =
    Concise.TransverseLab.Skew.conj b * Concise.TransverseLab.Skew.conj a
```

### [cjJ](ReturnTransverseLabAlgebra.lean#L27)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.conj a) = a
```

### [zero_add](ReturnTransverseLabAlgebra.lean#L29)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), Concise.TransverseLab.Skew.zero + a = a
```

### [neg_add](ReturnTransverseLabAlgebra.lean#L30)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), -a + a = Concise.TransverseLab.Skew.zero
```

### [one_mul](ReturnTransverseLabAlgebra.lean#L31)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), Concise.TransverseLab.Skew.one * a = a
```

### [add_left_comm](ReturnTransverseLabAlgebra.lean#L32)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c : F), a + (b + c) = b + (a + c)
```

### [add_cancel](ReturnTransverseLabAlgebra.lean#L34)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b c : F}, a + b = a + c → b = c
```

### [add_mul](ReturnTransverseLabAlgebra.lean#L38)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c : F), (a + b) * c = a * c + b * c
```

### [mul_zero](ReturnTransverseLabAlgebra.lean#L39)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  a * Concise.TransverseLab.Skew.zero = Concise.TransverseLab.Skew.zero
```

### [zero_mul](ReturnTransverseLabAlgebra.lean#L42)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  Concise.TransverseLab.Skew.zero * a = Concise.TransverseLab.Skew.zero
```

### [neg_unique](ReturnTransverseLabAlgebra.lean#L45)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b : F}, a + b = Concise.TransverseLab.Skew.zero → b = -a
```

### [neg_neg](ReturnTransverseLabAlgebra.lean#L47)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F), - -a = a
```

### [neg_zero](ReturnTransverseLabAlgebra.lean#L48)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  -Concise.TransverseLab.Skew.zero = Concise.TransverseLab.Skew.zero
```

### [neg_mul](ReturnTransverseLabAlgebra.lean#L49)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F), -a * b = -(a * b)
```

### [mul_neg](ReturnTransverseLabAlgebra.lean#L51)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F), a * -b = -(a * b)
```

### [neg_add_distrib](ReturnTransverseLabAlgebra.lean#L53)

Theorem · Skew planes and the commutativity criterion

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F), -(a + b) = -a + -b
```

### [cj0](ReturnTransverseLabAlgebra.lean#L55)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  Concise.TransverseLab.Skew.conj Concise.TransverseLab.Skew.zero = Concise.TransverseLab.Skew.zero
```

### [cjN](ReturnTransverseLabAlgebra.lean#L58)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  Concise.TransverseLab.Skew.conj (-a) = -Concise.TransverseLab.Skew.conj a
```

### [cj1](ReturnTransverseLabAlgebra.lean#L60)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  Concise.TransverseLab.Skew.conj Concise.TransverseLab.Skew.one = Concise.TransverseLab.Skew.one
```

### [invM](ReturnTransverseLabAlgebra.lean#L66)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero → Concise.TransverseLab.Skew.inv a * a = Concise.TransverseLab.Skew.one
```

### [neg_inj](ReturnTransverseLabAlgebra.lean#L67)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b : F}, -a = -b → a = b
```

### [minus_live](ReturnTransverseLabAlgebra.lean#L73)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  -Concise.TransverseLab.Skew.one ≠ Concise.TransverseLab.Skew.zero
```

### [cj_live](ReturnTransverseLabAlgebra.lean#L76)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero → Concise.TransverseLab.Skew.conj a ≠ Concise.TransverseLab.Skew.zero
```

### [inv_live](ReturnTransverseLabAlgebra.lean#L80)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero → Concise.TransverseLab.Skew.inv a ≠ Concise.TransverseLab.Skew.zero
```

### [solve](ReturnTransverseLabAlgebra.lean#L86)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero → ∀ (b : F), ∃ t, a * t = b
```

### [mul_cancel](ReturnTransverseLabAlgebra.lean#L89)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b c : F},
  a ≠ Concise.TransverseLab.Skew.zero → a * b = a * c → b = c
```

### [cancel_right](ReturnTransverseLabAlgebra.lean#L94)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b c : F},
  a ≠ Concise.TransverseLab.Skew.zero → b * a = c * a → b = c
```

### [medial](ReturnTransverseLabAlgebra.lean#L99)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b c d : F), a + b + (c + d) = a + c + (b + d)
```

### [add_solve](ReturnTransverseLabAlgebra.lean#L102)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F), ∃ c, a + c = b
```

## ReturnTransverseLabConverse

### [paired_scalar](ReturnTransverseLabConverse.lean#L23)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {A B : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop},
  sc_pair
      Concise.TransverseLab.Q A B →
    ∃ a,
      a ≠ Concise.TransverseLab.Skew.zero ∧
        ∀ (x y : Concise.TransverseLab.Pt F), A x y → y = Concise.TransverseLab.sm a x
```

### [paired_orders](ReturnTransverseLabConverse.lean#L47)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∀ (a b : F), a * b = b * a) →
    ∀ {A B C D : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop}
      {x y z : Concise.TransverseLab.Pt F},
      sc_pair
          Concise.TransverseLab.Q A B →
        sc_pair
            Concise.TransverseLab.Q C D →
          State.Chain
              A C x y →
            State.Chain
                C A x z →
              y = z
```

### [commutation_suffices](ReturnTransverseLabConverse.lean#L59)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∀ (a b : F), a * b = b * a) →
    cpx_datum
      Concise.TransverseLab.Q
```

### [contact_iff_commutative](ReturnTransverseLabConverse.lean#L73)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  cpx_datum
      Concise.TransverseLab.Q ↔
    ∀ (a b : F), a * b = b * a
```

## ReturnTransverseLabField

### [Skew](ReturnTransverseLabField.lean#L6)

Class · Skew planes and the commutativity criterion, Finite induced subtables, Construction of the quaternion algebra, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
Type → Type
```

## ReturnTransverseLabGeometry

### [act](ReturnTransverseLabGeometry.lean#L23)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} →
  (Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F) →
    Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop
```

### [isometry](ReturnTransverseLabGeometry.lean#L25)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {g : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F},
  (∀ (y : Concise.TransverseLab.Pt F), ∃ x, g x = y) →
    (∀ (x y : Concise.TransverseLab.Pt F),
        Concise.TransverseLab.h (g x) (g y) = Concise.TransverseLab.h x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.TransverseLab.Q Concise.TransverseLab.Q
        (Concise.TransverseLab.act g)
```

### [scale_align](ReturnTransverseLabGeometry.lean#L34)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Pt F} (a : F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Q k x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Q k
      (Concise.TransverseLab.sm a x)
```

### [line](ReturnTransverseLabGeometry.lean#L50)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    State.LineMotion
      Concise.TransverseLab.Q (Concise.TransverseLab.act (Concise.TransverseLab.sm a))
```

### [scalar_pair](ReturnTransverseLabGeometry.lean#L63)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    sc_pair
      Concise.TransverseLab.Q (Concise.TransverseLab.act (Concise.TransverseLab.sm a))
      (Concise.TransverseLab.act
        (Concise.TransverseLab.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a))))
```

### [swap_action](ReturnTransverseLabGeometry.lean#L72)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.TransverseLab.Q Concise.TransverseLab.Q
    (Concise.TransverseLab.act Concise.TransverseLab.flip)
```

### [swap_commutes](ReturnTransverseLabGeometry.lean#L75)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  rs_natural
    Concise.TransverseLab.Q (Concise.TransverseLab.act Concise.TransverseLab.flip)
    (Concise.TransverseLab.act (Concise.TransverseLab.sm a))
```

### [radial_trial](ReturnTransverseLabGeometry.lean#L84)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  pmv_keep
    Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
    (Concise.TransverseLab.act Concise.TransverseLab.flip)
```

### [translated](ReturnTransverseLabGeometry.lean#L111)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ex_shift
    Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
    (Concise.TransverseLab.act Concise.TransverseLab.shift)
```

### [no_fixed](ReturnTransverseLabGeometry.lean#L142)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  rg_recur
    Concise.TransverseLab.Q (Concise.TransverseLab.act Concise.TransverseLab.shift)
```

### [contact_base](ReturnTransverseLabGeometry.lean#L148)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  cpx_base
    Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
    (Concise.TransverseLab.act Concise.TransverseLab.shift)
```

## ReturnTransverseLabObstruction

### [all_orders](ReturnTransverseLabObstruction.lean#L25)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {X : Type} {R A B C D : X → X → Prop} {x y z : X},
  cpx_datum
      R →
    sc_pair
        R A B →
      sc_pair
          R C D →
        State.Chain
            A C x y →
          State.Chain
              C A x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow R y z
```

### [forces_commutation](ReturnTransverseLabObstruction.lean#L39)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  cpx_datum
      Concise.TransverseLab.Q →
    ∀ (a b : F), a * b = b * a
```

### [obstruction](ReturnTransverseLabObstruction.lean#L54)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∃ a b, Concise.TransverseLab.Skew.mul a b ≠ Concise.TransverseLab.Skew.mul b a) →
    cpx_base
        Concise.TransverseLab.Q Concise.TransverseLab.pe Concise.TransverseLab.po
        (Concise.TransverseLab.act Concise.TransverseLab.shift) ∧
      rg_recur
          Concise.TransverseLab.Q (Concise.TransverseLab.act Concise.TransverseLab.shift) ∧
        ¬cpx_datum
            Concise.TransverseLab.Q
```

### [separation](ReturnTransverseLabObstruction.lean#L62)

Theorem · Skew planes and the commutativity criterion

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∃ a b, Concise.TransverseLab.Skew.mul a b ≠ Concise.TransverseLab.Skew.mul b a) →
    ∃ X R e o M,
      cpx_base
          R e o M ∧
        rg_recur
            R M ∧
          ¬cpx_datum
              R
```

## ReturnTransverseLabPlane

### [Pt](ReturnTransverseLabPlane.lean#L10)

Abbrev · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
Type → Type
```

### [h](ReturnTransverseLabPlane.lean#L13)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → F
```

### [sm](ReturnTransverseLabPlane.lean#L14)

Def · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → F → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F
```

### [Q](ReturnTransverseLabPlane.lean#L15)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop
```

### [po](ReturnTransverseLabPlane.lean#L16)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F
```

### [pe](ReturnTransverseLabPlane.lean#L17)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F
```

### [pf](ReturnTransverseLabPlane.lean#L18)

Def · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F
```

### [flip](ReturnTransverseLabPlane.lean#L19)

Def · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
{F : Type} → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F
```

### [shift](ReturnTransverseLabPlane.lean#L20)

Def · Skew planes and the commutativity criterion, Finite induced subtables, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F
```

### [pair_eq](ReturnTransverseLabPlane.lean#L23)

Theorem · Skew planes and the commutativity criterion, Finite induced subtables, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} {a b c d : F}, a = c → b = d → (a, b) = (c, d)
```

### [h_zero](ReturnTransverseLabPlane.lean#L26)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h Concise.TransverseLab.po x = Concise.TransverseLab.Skew.zero
```

### [h_e](ReturnTransverseLabPlane.lean#L30)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h x Concise.TransverseLab.pe = x.fst
```

### [h_f](ReturnTransverseLabPlane.lean#L34)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h x Concise.TransverseLab.pf = x.snd
```

### [h_sym](ReturnTransverseLabPlane.lean#L38)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.Skew.conj (Concise.TransverseLab.h x y) = Concise.TransverseLab.h y x
```

### [sym](ReturnTransverseLabPlane.lean#L42)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.Q x y → Concise.TransverseLab.Q y x
```

### [h_left](ReturnTransverseLabPlane.lean#L47)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h (Concise.TransverseLab.sm a x) y = a * Concise.TransverseLab.h x y
```

### [h_right](ReturnTransverseLabPlane.lean#L51)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h x (Concise.TransverseLab.sm a y) =
    Concise.TransverseLab.h x y * Concise.TransverseLab.Skew.conj a
```

### [h_flip](ReturnTransverseLabPlane.lean#L54)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h (Concise.TransverseLab.flip x) (Concise.TransverseLab.flip y) =
    Concise.TransverseLab.h x y
```

### [h_shift](ReturnTransverseLabPlane.lean#L57)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x k : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h (Concise.TransverseLab.shift x) k =
    Concise.TransverseLab.Skew.conj k.fst + Concise.TransverseLab.h x k
```

### [sm_mul](ReturnTransverseLabPlane.lean#L61)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F) (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.sm a (Concise.TransverseLab.sm b x) = Concise.TransverseLab.sm (a * b) x
```

### [sm_one](ReturnTransverseLabPlane.lean#L64)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.sm Concise.TransverseLab.Skew.one x = x
```

### [radial_sm](ReturnTransverseLabPlane.lean#L67)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (c : F) (k : Concise.TransverseLab.Pt F),
  k = Concise.TransverseLab.sm c k ∨
    ¬∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q (Concise.TransverseLab.sm c k) z
```

### [eliminate](ReturnTransverseLabPlane.lean#L79)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Pt F},
  k.fst ≠ Concise.TransverseLab.Skew.zero →
    (∃ c, x = Concise.TransverseLab.sm c k) ∨ ∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q x z
```

### [dep](ReturnTransverseLabPlane.lean#L98)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Pt F},
  k ≠ Concise.TransverseLab.po →
    (k = x ∨ ¬∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q x z) →
      ∃ c, x = Concise.TransverseLab.sm c k
```

### [probe](ReturnTransverseLabPlane.lean#L111)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x k : Concise.TransverseLab.Pt F},
  Concise.TransverseLab.h x k ≠ Concise.TransverseLab.Skew.zero →
    ∃ c, Concise.TransverseLab.Q x (Concise.TransverseLab.sm c k)
```

### [same_half](ReturnTransverseLabPlane.lean#L117)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Pt F},
  (∀ (w : Concise.TransverseLab.Pt F),
      (k = w ∨ ¬∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q w z) →
        Concise.TransverseLab.Q x w → Concise.TransverseLab.Q y w) →
    Concise.TransverseLab.h x k ≠ Concise.TransverseLab.Skew.zero →
      Concise.TransverseLab.h x k = Concise.TransverseLab.h y k
```

### [same_value](ReturnTransverseLabPlane.lean#L133)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Pt F},
  (∀ (w : Concise.TransverseLab.Pt F),
      (k = w ∨ ¬∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q w z) →
        (Concise.TransverseLab.Q x w ↔ Concise.TransverseLab.Q y w)) →
    Concise.TransverseLab.h x k = Concise.TransverseLab.h y k
```

### [same_of_value](ReturnTransverseLabPlane.lean#L142)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Pt F},
  k ≠ Concise.TransverseLab.po →
    Concise.TransverseLab.h x k = Concise.TransverseLab.h y k →
      ∀ (w : Concise.TransverseLab.Pt F),
        (k = w ∨ ¬∃ z, Concise.TransverseLab.Q k z ∧ Concise.TransverseLab.Q w z) →
          (Concise.TransverseLab.Q x w ↔ Concise.TransverseLab.Q y w)
```

### [row_eq](ReturnTransverseLabPlane.lean#L148)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y : Concise.TransverseLab.Pt F},
  (∀ (w : Concise.TransverseLab.Pt F), Concise.TransverseLab.Q x w ↔ Concise.TransverseLab.Q y w) → x = y
```

## ReturnTransverseLabTurn

### [tilt](ReturnTransverseLabTurn.lean#L11)

Def · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → F → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F
```

### [tilt_adjoint](ReturnTransverseLabTurn.lean#L14)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (b : F) (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h (Concise.TransverseLab.tilt b x) y =
    Concise.TransverseLab.h x (Concise.TransverseLab.tilt (-b) y)
```

### [tilt_scale](ReturnTransverseLabTurn.lean#L21)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F) (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.tilt b (Concise.TransverseLab.sm a x) =
    Concise.TransverseLab.sm a (Concise.TransverseLab.tilt b x)
```

### [tilt_twice](ReturnTransverseLabTurn.lean#L29)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (b : F) (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.tilt (-b) (Concise.TransverseLab.tilt b x) =
    (x.fst * (Concise.TransverseLab.Skew.one + b * Concise.TransverseLab.Skew.conj b),
      x.snd * (Concise.TransverseLab.Skew.one + b * Concise.TransverseLab.Skew.conj b))
```

### [spin](ReturnTransverseLabTurn.lean#L39)

Def · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → F → F → Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F
```

### [spin_adjoint](ReturnTransverseLabTurn.lean#L41)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {b q : F},
  Concise.TransverseLab.Skew.conj q = q →
    (∀ (a : F), q * a = a * q) →
      ∀ (x y : Concise.TransverseLab.Pt F),
        Concise.TransverseLab.h (Concise.TransverseLab.spin b q x) y =
          Concise.TransverseLab.h x (Concise.TransverseLab.spin (-b) q y)
```

### [spin_undo](ReturnTransverseLabTurn.lean#L46)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {b q : F},
  (∀ (a : F), q * a = a * q) →
    q * q * (Concise.TransverseLab.Skew.one + b * Concise.TransverseLab.Skew.conj b) =
        Concise.TransverseLab.Skew.one →
      ∀ (x : Concise.TransverseLab.Pt F),
        Concise.TransverseLab.spin (-b) q (Concise.TransverseLab.spin b q x) = x
```

### [rotate](ReturnTransverseLabTurn.lean#L54)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.Q x Concise.TransverseLab.pe →
    ∃ g,
      (∀ (y : Concise.TransverseLab.Pt F), ∃ z, g z = y) ∧
        (∀ (y z : Concise.TransverseLab.Pt F),
            Concise.TransverseLab.h (g y) (g z) = Concise.TransverseLab.h y z) ∧
          ∃ a, g x = Concise.TransverseLab.sm a Concise.TransverseLab.pe
```

### [paired](ReturnTransverseLabTurn.lean#L74)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    ∀ (x y : Concise.TransverseLab.Pt F),
      Concise.TransverseLab.Q x y ↔
        Concise.TransverseLab.Q (Concise.TransverseLab.sm a x)
          (Concise.TransverseLab.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a)) y)
```

### [kept](ReturnTransverseLabTurn.lean#L86)

Theorem · Skew planes and the commutativity criterion, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x : Concise.TransverseLab.Pt F},
  (∀ (y : Concise.TransverseLab.Pt F),
      Concise.TransverseLab.Q Concise.TransverseLab.pe y → Concise.TransverseLab.Q x y) →
    x = Concise.TransverseLab.pe
```

## ReturnTransverseLabUnits

### [unit_action](ReturnTransverseLabUnits.lean#L22)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a * Concise.TransverseLab.Skew.conj a = Concise.TransverseLab.Skew.one →
    sc_pair
      Concise.TransverseLab.Q (Concise.TransverseLab.act (Concise.TransverseLab.sm a))
      (Concise.TransverseLab.act (Concise.TransverseLab.sm a))
```

### [unit_order](ReturnTransverseLabUnits.lean#L35)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b : F},
  a * Concise.TransverseLab.Skew.conj a = Concise.TransverseLab.Skew.one →
    b * Concise.TransverseLab.Skew.conj b = Concise.TransverseLab.Skew.one →
      a * b ≠ b * a →
        have P := Concise.TransverseLab.act (Concise.TransverseLab.sm a);
        have A := Concise.TransverseLab.act (Concise.TransverseLab.sm b);
        have T := fun x y => ∃ z, A z x ∧ P z y;
        ¬∃ u v t,
            State.Chain
                T A Concise.TransverseLab.pe u ∧
              State.Chain
                  A T Concise.TransverseLab.pe v ∧
                Concise.TransverseLab.Q u t ∧ Concise.TransverseLab.Q v t
```

### [unit_failure](ReturnTransverseLabUnits.lean#L68)

Theorem · Skew planes and the commutativity criterion, Two explicit skew-adjoint turns, Growth and failure of the cyclic condition

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a b : F},
  a * Concise.TransverseLab.Skew.conj a = Concise.TransverseLab.Skew.one →
    b * Concise.TransverseLab.Skew.conj b = Concise.TransverseLab.Skew.one →
      a * a = -Concise.TransverseLab.Skew.one →
        Concise.TransverseLab.Skew.one ≠ -Concise.TransverseLab.Skew.one →
          a * b ≠ b * a →
            have P := Concise.TransverseLab.act (Concise.TransverseLab.sm a);
            have i := Concise.TransverseLab.sm a Concise.TransverseLab.pe;
            have j := Concise.TransverseLab.sm (Concise.TransverseLab.Skew.conj a) Concise.TransverseLab.pe;
            have A := Concise.TransverseLab.act (Concise.TransverseLab.sm b);
            have T := fun x y => ∃ z, A z x ∧ P z y;
            pmv_pair
                Concise.TransverseLab.Q P P ∧
              P Concise.TransverseLab.pe i ∧
                P j Concise.TransverseLab.pe ∧
                  Concise.TransverseLab.Q i j ∧
                    ¬Concise.TransverseLab.Q j j ∧
                      pmv_pair
                          Concise.TransverseLab.Q A A ∧
                        ¬∃ u v t,
                            State.Chain
                                T A Concise.TransverseLab.pe u ∧
                              State.Chain
                                  A T Concise.TransverseLab.pe v ∧
                                Concise.TransverseLab.Q u t ∧ Concise.TransverseLab.Q v t
```

