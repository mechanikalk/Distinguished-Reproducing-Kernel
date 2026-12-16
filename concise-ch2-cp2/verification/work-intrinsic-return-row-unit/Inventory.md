# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| unscaled | 12 | 0 |
| input | 23 | 0 |
| period | 153 | 88 |
| selection | 195 | 120 |
| calculation | 207 | 129 |
| reference | 571 | 441 |
| length | 586 | 450 |
| tables | 852 | 664 |
| return | 929 | 716 |
| models | 10,419 | 8,047 |
| pure | 939 | 724 |
| alllocal | 10,501 | 8,113 |
| direct | 939 | 724 |
| cumulative | 13,858 | 10,904 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [un_mul](UnitCarry.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B C : Y},
          F a A →
            F b B →
              F c C →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o a b c ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    R E O A B C)
```

### [un_value](UnitCarry.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B C : Y},
          F a A →
            F b B →
              F c C →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o a b c ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    R E O A B C)
```

### [un_cube](UnitCarry.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B : Y},
          F a A →
            F b B →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
                  Q e o a b ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
                  R E O A B)
```

### [un_recip](UnitCarry.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B : Y},
          F a A →
            F b B →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
                  Q e o a b ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
                  R E O A B)
```

### [un_compact](UnitCarry.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B C : Y},
          F a A →
            F b B →
              F c C →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                    Q e o a b c ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                    R E O A B C)
```

### [un_partner](UnitCarry.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        ∀ {A B C : Y},
          F a A →
            F b B →
              F c C →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                    Q e o a b c ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                    R E O A B C)
```

### [un_grid](UnitCore.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [un_marked](UnitCore.lean#L48)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
```

### [un_at](UnitCore.lean#L52)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [un_axes](UnitCore.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_grid
      Q e o D P →
    ∀ {a : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q H J ∧
              H e a
```

### [un_outside](UnitCore.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [un_reflection](UnitCore.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
      Q e →
    ∀ (H J : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J
```

### [un_touch](UnitCore.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {D P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_grid
      Q e o D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
        Q x t → Q y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [un_moving](UnitCore.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
        Q e
```

### [un_excluded](UnitCore.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e a → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o
```

### [un_faithful](UnitCore.lean#L129)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        A e a →
          H e b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
              (∀ (x y u v : X),
                  A x u →
                    H y v →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) ∧
                ∀ (x y z : X), B x z → J y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [un_cyclic](UnitCore.lean#L150)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.phl_read
      Q e P
```

### [un_exact](UnitCore.lean#L168)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J
```

### [un_phase](UnitCore.lean#L171)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ∃ T,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T
```

### [un_cross](UnitCore.lean#L178)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A x a → B b a → P b u → B c x → P c d → A d v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_outer](UnitCore.lean#L189)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          A A x a →
        B b a →
          P b u →
            B c x →
              P c d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    A A d v →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_middle](UnitCore.lean#L203)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          A A x a →
        B b a →
          B c x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                A A c d →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b d
```

### [un_square](UnitCore.lean#L220)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          A A x a →
        P a u →
          P x b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                A A b v →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_root](UnitCore.lean#L234)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      ∃ A B,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q A B ∧
          ∀ (x y z : X),
            H x y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  A A x z →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [un_central](UnitCore.lean#L244)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → P a u → P x b → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_normal](UnitCore.lean#L255)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → J u a → J b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_rigidity](UnitDouble.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o a a e →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e
```

### [un_double](UnitDouble.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e d →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e d ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d o ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o d d e
```

### [un_carry](UnitFamily.lean#L45)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E : Y} {L : X → X → X → Prop} {U V : Y → Y → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        R E U V →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
        F e E →
          ∃ o O,
            Concise.NativeIncidencePlane.Origin Q o ∧
              Concise.NativeIncidencePlane.Origin R O ∧
                F o O ∧
                  ∀ (a b c : X) (A B C : Y),
                    F a A →
                      F b B →
                        F c C →
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum R A B C) ∧
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a b c ↔
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  R E O A B C) ∧
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                    Q e o a b c ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                    R E O A B C) ∧
                                (K a b c ↔ U A B C) ∧ (L a b c ↔ V A B C)
```

### [un_unique](UnitFamily.lean#L67)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e i : X} {L U V : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q i U V →
      ∃ H,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧
          H e i ∧ ∀ (x y z a b c : X), H x a → H y b → H z c → (K x y z ↔ U a b c) ∧ (L x y z ↔ V a b c)
```

### [un_pointwise](UnitFamily.lean#L80)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e i : X} {L U V : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q i U V →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e i →
        ∀ (x y z : X), (K x y z ↔ U x y z) ∧ (L x y z ↔ V x y z)
```

### [un_axis_at](UnitFree.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
          Q i
```

### [un_free](UnitFree.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
        Q x ↔
      ∃ y, Q x y)
```

### [un_move_root](UnitGrid.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q A B →
          A e a →
            ∃ G T t u v b,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                  Q G T ∧
                G i t ∧
                  G t b ∧
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b a ∧
                      D i u ∧ D t v ∧ ∃ c, G u c ∧ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v c
```

### [un_grid_at](UnitGrid.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            ∃ U,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_grid
                Q i o
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_turn_sat
                  Q D)
                U
```

### [unscaled](UnitInput.lean#L8)

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [un_literal](UnitLiteral.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.unscaled Q ↔
    ∃ e,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
        Q e
```

### [un_forget](UnitLiteral.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P
```

### [un_weaken](UnitLiteral.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.rows Q → Concise.ContactInput.unscaled Q
```

### [un_mark_norm](UnitMeasure.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q x ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x e)
```

### [un_transitive](UnitMeasure.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q e →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q x ↔
      ∃ V, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧ V e x)
```

### [un_recognize](UnitMeasure.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {x : X},
  Concise.ContactInput.unscaled Q →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q x ↔
      Q x x ∨ ∃ n u, (∀ (t : X), ¬Q u t) ∧ Concise.ContactInput.shiftBy Q x n u ∧ Q n x)
```

### [un_positive](UnitMeasure.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o x →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          Q x ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e)
```

### [un_distinction](UnitMeasure.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ d,
      Concise.ContactInput.shiftBy Q e e d ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
            Q d ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
              Q d
```

### [un_solution](UnitMeasure.lean#L90)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {x : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q x K L ↔
    Concise.ContactInput.unscaled Q ∧
      (Q x x ∨ ∃ n u, (∀ (t : X), ¬Q u t) ∧ Concise.ContactInput.shiftBy Q x n u ∧ Q n x) ∧
        Concise.ContactInput.readings Q x K L
```

### [un_examples](UnitModels.lean#L45)

```lean
∃ X Y Q R e d i b K L U V,
  Concise.ContactInput.unscaled Q ∧
    Concise.ContactInput.unscaled R ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
            R i U V ∧
          (Concise.ContactInput.shiftBy Q e e d ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
                  Q d ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                    Q d) ∧
            (Concise.ContactInput.shiftBy R i i b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
                    R b ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                      R b) ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_twice
                    Q e K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_twice
                    R i U ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                      K
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                        L
                        (Concise.ContactInput.unscaled Q ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
                              Q d ∧
                            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                                Q d)) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                      U
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                        V
                        (Concise.ContactInput.unscaled R ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
                              R b ∧
                            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                                R b))
```

### [un_level](UnitNorm.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x e ↔
      Q x x ∨ ∃ n, Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x n o ∧ Q n x)
```

### [un_norm](UnitNorm.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o a a e
```

### [un_orbit](UnitOrbit.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x e →
      ∃ V, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧ V e x
```

### [un_step](UnitOrigin.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [un_axis](UnitOrigin.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [un_part](UnitOrigin.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    M x u →
      Q x e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∨
          ∃ t a V,
            Concise.NativeIncidencePlane.Radial Q f t ∧
              Q u t ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                  V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [un_local](UnitOrigin.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ∀ (x : X),
      Q x e →
        ∃ a V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [un_pin](UnitOrigin.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    M x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [un_joint](UnitOrigin.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ∀ (x y : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q e y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                Q f y →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [un_miss](UnitOrigin.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ¬∃ k, Q e k ∧ Q o k
```

### [un_fixed](UnitOrigin.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
      Q o
```

### [un_alone](UnitOrigin.lean#L95)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Q o x → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o
```

### [un_origin](UnitOrigin.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o
```

### [un_incoming](UnitOrigin.lean#L153)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ∃ H J i k u v,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J ∧
        H e i ∧ H i k ∧ Q k e ∧ D e u ∧ D i v ∧ H u v
```

### [un_period](UnitPeriod.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i k : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q A B →
              A i a → Q a i → A a b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b i
```

### [un_other](UnitPhase.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        H x a → T u a → T b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [un_paths](UnitPhase.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        ∃ U,
          (∃ T a b,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                  Q U T ∧
                U i a ∧ T b i ∧ ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b) ∧
            ∀ (A B : X → X → Prop) (a : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                  Q A B →
                A i a →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_path
                    U A B i a
```

### [un_support](UnitReturn.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q x ↔
    ∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q x K L
```

### [un_marks](UnitReturn.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.unscaled Q →
    ∀ (x : X),
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
            Q x ↔
          ∃ y, Q x y) ∧
        ((∃ K L,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
              Q x K L) ↔
          Q x x ∨ ∃ n u, (∀ (t : X), ¬Q u t) ∧ Concise.ContactInput.shiftBy Q x n u ∧ Q n x)
```

### [un_return](UnitReturn.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.unscaled Q →
    have R :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tl_missing
        (Concise.ContactInput.translateAll Q);
    ∃ e o i n K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.ContactInput.readings Q e K L ∧
          Concise.ContactInput.readings R e K L ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i i n ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                    Q e o i K L ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                      R e o i K L ∧
                    ∀ (T : Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                          K L
                          (Concise.ContactInput.unscaled Q ∧
                            Concise.ContactInput.rows Q ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q R ∧
                                Concise.ContactInput.unscaled R ∧
                                  (∀ (x : X),
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
                                            Q x ↔
                                          ∃ y, Q x y) ∧
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                                              Q x ↔
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                              Q e o x x e) ∧
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
                                              Q e o x →
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                                                Q x ↔
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e))) ∧
                                    (∀ (a : X) (U V : X → X → X → Prop),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
                                            Q a U V →
                                          ∃ H,
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧
                                              H e a ∧
                                                ∀ (x y z b c d : X),
                                                  H x b →
                                                    H y c →
                                                      H z d → (K x y z ↔ U b c d) ∧ (L x y z ↔ V b c d)) ∧
                                      ∀ (Z W : Prop),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                            K L Z W →
                                          (W ↔ Z))
                          T →
                        T
```

### [un_move_shift](UnitSelect.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H f j →
          ∃ N,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
                Q N ∧
              N o i ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
                  Q i j N
```

### [un_normalize](UnitSelect.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            D e u →
              D i v →
                H u v →
                  ∃ j N U,
                    H f j ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                        Q i o j N
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_turn_sat
                          Q D)
                        U
```

### [un_select](UnitSelect.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    ∃ i k H J,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J ∧
        H e i ∧
          H i k ∧
            Q k e ∧
              ∃ j N U,
                H f j ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                    Q i o j N
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_turn_sat
                      Q D)
                    U
```

### [un_rows](UnitSelect.lean#L78)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.unscaled Q → Concise.ContactInput.rows Q
```

### [un_iff](UnitSelect.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.unscaled Q ↔ Concise.ContactInput.rows Q
```

### [un_shift](UnitShift.lean#L41)

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → X → Prop
```

### [un_parallel](UnitShift.lean#L44)

```lean
∀ {X : Type} {Q H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
        Q H
```

### [un_shift_map](UnitShift.lean#L53)

```lean
∀ {X : Type} {Q M H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q M →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_shift
            H J M)
```

### [un_along](UnitShift.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e a i : X} {H : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
      Q H →
    H e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q i a
```

### [un_hit](UnitShift.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e b i u t : X} {H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H b u →
          Concise.NativeIncidencePlane.Radial Q e t →
            Q b t → ∃ v, Concise.NativeIncidencePlane.Radial Q i v ∧ Q u v
```

### [un_shift_step](UnitShift.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f i j : X} {M H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H f j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
              Q e f M →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
              Q i j
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_shift
                H J M)
```

### [un_turn](UnitTurn.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y u v t : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e t →
        D e u →
          D t v →
            A u v → A x y → D x a → D y b → A a c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b c
```

### [un_turn_sat](UnitTurn.lean#L54)

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
```

### [un_turn_bridge](UnitTurn.lean#L58)

```lean
∀ {X : Type} {Q D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    (∀ (x y : X), Q x y → Q y x) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_turn_sat
          Q D)
```

### [un_turn_points](UnitTurn.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        D e u →
          D i v →
            H u v →
              H f j →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_turn_sat
                    Q D j i ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                    Q i j
```

