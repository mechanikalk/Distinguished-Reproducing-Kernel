# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| motion | 150 | 83 |
| arithmetic | 483 | 369 |
| geometry | 485 | 371 |
| star | 426 | 316 |
| pair | 428 | 318 |
| quarter | 445 | 328 |
| spread | 480 | 367 |
| cubic | 517 | 397 |
| solution | 507 | 374 |
| registration | 509 | 376 |
| chart | 2,203 | 1,761 |
| inhabited | 11,018 | 8,549 |
| models | 11,323 | 8,791 |
| globalrecord | 11,019 | 8,550 |
| pure | 634 | 494 |
| alllocal | 11,482 | 8,939 |
| direct | 634 | 494 |
| cumulative | 13,140 | 10,296 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [am_refl](ReturnArithmeticAction.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {x : X}, Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x x
```

### [am_rev](ReturnArithmeticAction.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y x
```

### [am_trans](ReturnArithmeticAction.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [am_along](ReturnArithmeticAction.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [am_unit](ReturnArithmeticAction.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e e
```

### [am_exact](ReturnArithmeticAction.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J
```

### [am_one_live](ReturnArithmeticAction.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o
```

### [am_full](ReturnArithmeticAction.lean#L55)

```lean
∀ {X : Type} {Q H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
      Q H J →
    ∃ A,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q A J ∧
        ∀ (a b x y : X),
          H a b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a x →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b y → A x y
```

### [am_both](ReturnArithmeticAction.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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
                      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)) ∧
                ∀ (x y u v : X),
                  B x u →
                    J y v →
                      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)
```

### [am_mul](ReturnArithmeticAction.lean#L80)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [am_of](ReturnArithmeticAction.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
      Q H J →
    H e a →
      H x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x y
```

### [am_congr](ReturnArithmeticAction.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b y v →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [am_move](ReturnArithmeticAction.lean#L95)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b y v
```

### [am_one_left](ReturnArithmeticAction.lean#L103)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
    Q e o e x x
```

### [am_one_right](ReturnArithmeticAction.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a e a
```

### [am_zero_left](ReturnArithmeticAction.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
    Q e o o x o
```

### [am_total](ReturnArithmeticAction.lean#L113)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ∀ (x : X),
        ∃ u,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a x u ∧
            ∀ (v : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o a x v →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v u
```

### [ab_zero](ReturnArithmeticBridge.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ↔ a = o)
```

### [ab_mul](ReturnArithmeticBridge.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a b c ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
          Q e o a b c)
```

### [ab_star](ReturnArithmeticBridge.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_star
          Q e o a b)
```

### [ab_add](ReturnArithmeticBridge.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Radial Q e b →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_add
              Q e o M a b c)
```

### [ab_sub](ReturnArithmeticBridge.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Radial Q e b →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c b a ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_sub
              Q e o M a b c)
```

### [ab_value](ReturnArithmeticBridge.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y a ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ent_kernel
          Q e y x a)
```

### [ab_chart](ReturnArithmeticBridge.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      ∃ A Y R F E I O,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q A A ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q A) R F ∧
            F e E ∧
              F o O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                    ∀ (a b z : X) (a' b' z' : Y),
                      Concise.NativeIncidencePlane.Radial Q e a →
                        Concise.NativeIncidencePlane.Radial Q e b →
                          Concise.NativeIncidencePlane.Radial Q e z →
                            F a a' →
                              F b b' →
                                F z z' →
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                        Q e o a b z ↔
                                      Concise.NativeIncidencePlane.Times R E I a' b' z') ∧
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b z ↔
                                      Concise.NativeIncidencePlane.Plus R E I a' b' z')
```

### [az_phase](ReturnArithmeticCentral.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ T,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T
```

### [az_cross](ReturnArithmeticCentral.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A x a → B b a → P b u → B c x → P c d → A d v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_outer](ReturnArithmeticCentral.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [az_middle](ReturnArithmeticCentral.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [az_square](ReturnArithmeticCentral.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [az_root](ReturnArithmeticCentral.lean#L100)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [az_central](ReturnArithmeticCentral.lean#L110)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → P a u → P x b → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_normal](ReturnArithmeticCentral.lean#L121)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → J u a → J b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_centre](ReturnArithmeticCentral.lean#L134)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    P e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i a u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a i v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_normal_mul](ReturnArithmeticCentral.lean#L143)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e a →
        J b e →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a b u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o b a v →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_other](ReturnArithmeticCentral.lean#L156)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        H x a → T u a → T b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_other_centre](ReturnArithmeticCentral.lean#L167)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a j u v : X} {D M P T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T →
      T j e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o j a u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a j v →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [az_separate](ReturnArithmeticCentral.lean#L177)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j u v : X} {D M P T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T →
      P e i →
        T j e →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i a u →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o j a v →
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v ↔
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o)
```

### [az_rotate](ReturnArithmeticCommutative.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b c y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x c z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a y z
```

### [az_expand](ReturnArithmeticCommutative.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j x y z u t : X} {D M P : X → X → Prop} {p r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o c z t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a x i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a y p →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o b x s →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o b y j →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p s r →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i r u →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u j t
```

### [az_norm](ReturnArithmeticCommutative.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a c
```

### [az_exchange](ReturnArithmeticCommutative.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o i a x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a i x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i b y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o i c z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a y z
```

### [az_mixed](ReturnArithmeticCommutative.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y t : X} {D M P : X → X → Prop} {p q r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ {a b c x y z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o a x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o b y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o c z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o b y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a y p →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o y a q →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o x b r →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o b x s →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p s t →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q r t
```

### [az_difference](ReturnArithmeticCommutative.lean#L106)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d t : X} {D M P : X → X → Prop} {p q r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p s t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q r t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q d p →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q s d r
```

### [az_diff_axis](ReturnArithmeticCommutative.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d : X} {D M P : X → X → Prop} {p q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e p →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q d p →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e d
```

### [az_scaled](ReturnArithmeticCommutative.lean#L128)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i j k l x y u v t : X} {D M P T : X → X → Prop} {p q r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ {a b c x y z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o a x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o b y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o c z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q P T →
        P e i →
          T j e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o a x →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o b y →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o a y p →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o y a q →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o x b r →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o b x s →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o i p u →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o i q v →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o j r k →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o j s l →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u l t →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v k t
```

### [az_commute](ReturnArithmeticCommutative.lean#L159)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ {a b c x y z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o a x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o b y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o c z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b a d →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c d
```

### [az_actions](ReturnArithmeticCommutative.lean#L195)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ {a b c x y z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o a x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o b y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o c z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b y u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b x z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a z v →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [ac_shift](ReturnArithmeticCubic.lean#L43)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [ac_recip](ReturnArithmeticCubic.lean#L47)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [ac_compact](ReturnArithmeticCubic.lean#L51)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [ac_partner](ReturnArithmeticCubic.lean#L55)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [ac_recip_total](ReturnArithmeticCubic.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ∃ z,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
          Q e o a z
```

### [ac_recip_zero](ReturnArithmeticCubic.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
        Q e o a z →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o)
```

### [ac_recip_unique](ReturnArithmeticCubic.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
        Q e o a z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
          Q e o b t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [ac_shift_total](ReturnArithmeticCubic.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ∃ z,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
            Q e o a z ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z
```

### [ac_shift_unique](ReturnArithmeticCubic.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
        Q e o a z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
          Q e o b t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [ac_shift_zero](ReturnArithmeticCubic.lean#L98)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
        Q e o a z →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o)
```

### [ac_compact_unique](ReturnArithmeticCubic.lean#L108)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        Q e o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o x y t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [ac_partner_unique](ReturnArithmeticCubic.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
          Q e o x y t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [ac_total](ReturnArithmeticCubic.lean#L121)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X),
      (∃ z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
              Q e o x y z ∧
            ∀ (t : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                  Q e o x y t →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
        ∃ z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o x y z ∧
            ∀ (t : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                  Q e o x y t →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z
```

### [ac_contacts](ReturnArithmeticCubic.lean#L134)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
        (Q x y ↔ Q a e) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o x y ↔
            Q a n)
```

### [ac_level](ReturnArithmeticCubic.lean#L139)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        Q b t → (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ↔ Q a t)
```

### [ac_compact_zero](ReturnArithmeticCubic.lean#L143)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        Q e o x y z →
      (Q e e →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o x y)) ∧
        (¬Q e e → (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔ Q x y))
```

### [ac_partner_zero](ReturnArithmeticCubic.lean#L158)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o x y z →
      (Q e e → (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔ Q x y)) ∧
        (¬Q e e →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o x y))
```

### [ac_unit](ReturnArithmeticCubic.lean#L172)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o x y e ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
          Q e o x y e
```

### [ac_decode](ReturnArithmeticCubic.lean#L180)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ {V : X → X → Prop},
      (∀ (x y : X), V x y → V y x) →
        (∀ (x : X), Concise.NativeIncidencePlane.Origin V x → Concise.NativeIncidencePlane.Origin Q x) →
          (∀ (x y : X),
              ∃ z, K x y z ∧ ∀ (t : X), K x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) →
            (∀ {x y : X},
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o x y o →
                  K x y e) →
              (∀ {x y z : X}, K x y z → (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔ V x y)) →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent V
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
```

### [ac_links](ReturnArithmeticCubic.lean#L204)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Q e e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o)) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o))) ∧
      (¬Q e e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o)) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o)))
```

### [ac_star_product](ReturnArithmeticCubic.lean#L227)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o b y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o x y z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o c z
```

### [ac_star_shift](ReturnArithmeticCubic.lean#L233)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
          Q e o a z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
            Q e o b t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o z t
```

### [ac_star_recip](ReturnArithmeticCubic.lean#L241)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
          Q e o a z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
            Q e o b t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o z t
```

### [ac_swap](ReturnArithmeticCubic.lean#L252)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y x b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b
```

### [ac_hermitian](ReturnArithmeticCubic.lean#L257)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ {x y z t : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
              Q e o y x t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o z t) ∧
      ∀ {x y z t : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
            Q e o x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o y x t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o z t
```

### [ac_duality](ReturnArithmeticCubic.lean#L271)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o u y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
            Q e o x y t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
            Q e o z t
```

### [ac_move](ReturnArithmeticCubic.lean#L284)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o u v t) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o u v t)
```

### [ac_dual_iff](ReturnArithmeticCubic.lean#L297)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o u y z →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
            Q e o x y t ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
            Q e o z t)
```

### [ac_vanish](ReturnArithmeticCubic.lean#L305)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Q e e →
        (∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o x y o ↔
              Q x y) ∧
          ∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o x y o ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                Q o x y) ∧
      (¬Q e e →
        (∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o x y o ↔
              Q x y) ∧
          ∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o x y o ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                Q o x y)
```

### [ac_disjoint](ReturnArithmeticCubic.lean#L334)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        Q e o x y o →
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
          Q e o x y o
```

### [ac_marks](ReturnArithmeticCubic.lean#L343)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o e e o ∧
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o e e o
```

### [ac_from_rows](ReturnArithmeticCubic.lean#L353)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o,
      Concise.NativeIncidencePlane.Origin Q o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o ∧
          (Q e e ∨ ¬Q e e) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                  Q e o e e o ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                    Q e o e e o) ∧
              (∀ (x y : X),
                  (∃ z,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                          Q e o x y z ∧
                        ∀ (t : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                              Q e o x y t →
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                    ∃ z,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                          Q e o x y z ∧
                        ∀ (t : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                              Q e o x y t →
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                (∀ {x y z t : X},
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                        Q e o x y z →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                          Q e o y x t →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                          Q e o z t) ∧
                  (∀ {x y z t : X},
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                          Q e o x y z →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                            Q e o y x t →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                            Q e o z t) ∧
                    (∀ {x u y z t : X},
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u o →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                              Q e o u y z →
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                                Q e o x y t ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
                                Q e o z t)) ∧
                      (Q e e →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                                  Q e o)) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                Q o)
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                                  Q e o))) ∧
                        (¬Q e e →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                                  Q e o)) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                Q o)
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                                  Q e o)))
```

### [au_motion](ReturnArithmeticDecode.lean#L39)

```lean
∀ {X : Type} {Q N H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        N H J
```

### [au_marked](ReturnArithmeticDecode.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
        Q e o f M D P →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
        N e o f M D P
```

### [au_mul](ReturnArithmeticDecode.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        N e o a x y
```

### [au_value](ReturnArithmeticDecode.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        N e o x y a
```

### [au_shift](ReturnArithmeticDecode.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a z : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
        Q e o a z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
        N e o a z
```

### [au_compact](ReturnArithmeticDecode.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        Q e o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        N e o x y z
```

### [au_partner](ReturnArithmeticDecode.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        N e o x y z
```

### [ad_aligned](ReturnArithmeticDist.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      (∀ {k x y u v : X},
          ¬Concise.NativeIncidencePlane.Origin Q k →
            N x u →
              N y v → Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
        N o o → N x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [ad_spread](ReturnArithmeticDist.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      (∀ {k x y u v : X},
          ¬Concise.NativeIncidencePlane.Origin Q k →
            N x u →
              N y v → Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
        N o o →
          N x y →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
              ∀ (a b : X),
                N a b →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                    Concise.NativeIncidencePlane.Radial Q a x
```

### [ad_rigid](ReturnArithmeticDist.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      (∀ (a : X), ∃ b, N a b) →
        (∀ {k x y u v : X},
            ¬Concise.NativeIncidencePlane.Origin Q k →
              N x u →
                N y v →
                  Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
          N o o → N e e → N x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [ad_back](ReturnArithmeticDist.lean#L103)

```lean
∀ {X : Type} {Q : X → X → Prop} {o a b k x y u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
      Q o →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y v b →
          Concise.NativeIncidencePlane.Same Q k x y →
            Concise.NativeIncidencePlane.Same Q k a b → Concise.NativeIncidencePlane.Same Q k u v
```

### [ad_agree](ReturnArithmeticDist.lean#L113)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
        Q o →
      (∀ (x : X), ∃ y, A x y) →
        (∀ (x : X), ∃ y, B x y) →
          (∀ {k x y u v : X},
              ¬Concise.NativeIncidencePlane.Origin Q k →
                A x u →
                  A y v →
                    Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
            (∀ {k x y u v : X},
                ¬Concise.NativeIncidencePlane.Origin Q k →
                  B x u →
                    B y v →
                      Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
              A o o →
                B o o → A e a → B e a → A x u → B x v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [ad_axis](ReturnArithmeticDist.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [ad_compare](ReturnArithmeticDist.lean#L143)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v
```

### [ad_right](ReturnArithmeticDist.lean#L158)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
        Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b x v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o c x t →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v t
```

### [ad_iff](ReturnArithmeticDist.lean#L186)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
        Q o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u ↔
        ∃ N,
          (∀ (y : X), ∃ v, N y v) ∧
            (∀ {k y z v t : X},
                ¬Concise.NativeIncidencePlane.Origin Q k →
                  N y v →
                    N z t →
                      Concise.NativeIncidencePlane.Same Q k y z → Concise.NativeIncidencePlane.Same Q k v t) ∧
              N o o ∧ N e a ∧ N x u)
```

### [ah_comm](ReturnArithmeticField.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a d →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c d
```

### [ah_reverse](ReturnArithmeticField.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a c
```

### [ah_anisotropic](ReturnArithmeticField.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [ah_symmetric](ReturnArithmeticField.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y x b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b
```

### [ah_add_right](ReturnArithmeticField.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o t x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o t y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o t z c
```

### [ah_right](ReturnArithmeticField.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a c t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o x z t
```

### [ah_subtract](ReturnArithmeticField.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        ∃ c,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c b a ∧
              ∀ (d : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d b a →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d c
```

### [ah_sum](ReturnArithmeticField.lean#L89)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        ∃ c,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c ∧
              ∀ (d : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b d →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d c
```

### [ap_coordinates](ReturnArithmeticForm.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o z e a ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o z f b
```

### [ap_formula](ReturnArithmeticForm.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c y t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o d f y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o c i →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o d j →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o a i u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o b j v →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v k →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                        Q e o z t k
```

### [ap_total](ReturnArithmeticForm.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X),
      ∃ u,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y u ∧
          ∀ (v : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o x y v →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v u
```

### [ap_star_add](ReturnArithmeticForm.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ {a b c x y z : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o b y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o c z
```

### [ap_contact](ReturnArithmeticForm.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
      Q e o x y a →
    (Q x y ↔ Q a e)
```

### [ap_scalar](ReturnArithmeticForm.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o a e a
```

### [af_orbit](ReturnArithmeticFour.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q H J ∧
              H a b
```

### [af_change](ReturnArithmeticFour.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          ∀ (x y : X), Concise.NativeIncidencePlane.Same Q b x y ↔ Concise.NativeIncidencePlane.Same Q a x y
```

### [af_back](ReturnArithmeticFour.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q b a
```

### [af_shorten](ReturnArithmeticFour.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q u a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q u b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b
```

### [af_separate](ReturnArithmeticFour.lean#L102)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates Q a b
```

### [af_foot](ReturnArithmeticFour.lean#L117)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X), ∃ v, Concise.NativeIncidencePlane.Same Q f o v ∧ Concise.NativeIncidencePlane.Same Q e x v
```

### [af_live](ReturnArithmeticFour.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q f
```

### [af_cross](ReturnArithmeticFour.lean#L140)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q e f
```

### [af_partner](ReturnArithmeticFour.lean#L151)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      ∃ l,
        ¬Concise.NativeIncidencePlane.Origin Q l ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q k l ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q k l
```

### [ra_four](ReturnArithmeticFour.lean#L173)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four Q
```

### [ah_metric](ReturnArithmeticGeometry.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o ↔
      ∃ q t,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
            Q e o x y q t ∧
          (∀ (i j : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                  Q e o x y i j →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i q ∧
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q j t) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o q q ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o t t ∧
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                        Q e o x y o) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q e ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                        Q e o x y o))
```

### [ah_coordinates](ReturnArithmeticGeometry.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      ∃ a b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x e a ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o x f b ∧
            ∀ (y : X),
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o y e a ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o y f b
```

### [ah_geometry](ReturnArithmeticGeometry.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        (∀ (x : X),
            ∃ a b,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x e a ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o x f b ∧
                  ∀ (y : X),
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                          Q e o y e a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                          Q e o y f b) ∧
          (∀ (x y : X),
              ∃ a,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o x y a ∧
                  (Q x y ↔ Q a e) ∧
                    ∀ (b : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                          Q e o x y b →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b a) ∧
            (∀ (x a : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o x x a →
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ↔
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)) ∧
              (∀ (x y a b : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                      Q e o x y a →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                        Q e o y x b →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                        Q e o a b) ∧
                (∀ (x y : X),
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∧
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o ↔
                      ∃ q t,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                            Q e o x y q t ∧
                          (∀ (i j : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                                  Q e o x y i j →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i q ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q j t) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                  Q e o q q ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                    Q e o t t ∧
                                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                        Q e o x y o) ∧
                                    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q e ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                        Q e o x y o)) ∧
                  ∀ (l m x y u v q t : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o l x u →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o m y v →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q l o →
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q m o →
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                                Q e o x y q t ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                                Q e o u v q t)
```

### [ag_laws](ReturnArithmeticGroup.lean#L41)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [ag_rows](ReturnArithmeticGroup.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z c →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c)
```

### [ag_group](ReturnArithmeticGroup.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four Q →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
          Q o
```

### [ag_classify](ReturnArithmeticGroup.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ∨ ∃ k, Q x k
```

### [ag_select](ReturnArithmeticGroup.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
        Q o →
      Concise.NativeIncidencePlane.Origin Q a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum Q fun x y z =>
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ∧
            (¬Concise.NativeIncidencePlane.Origin Q x →
              ¬Concise.NativeIncidencePlane.Origin Q y → Concise.NativeIncidencePlane.Origin Q z → z = a)
```

### [ag_pin](ReturnArithmeticGroup.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
        Q o →
      ∀ (a : X), Concise.NativeIncidencePlane.Origin Q a → a = o
```

### [ag_named](ReturnArithmeticGroup.lean#L140)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
        Q o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
          Q o ↔
        ∀ (a : X), Concise.NativeIncidencePlane.Origin Q a → a = o)
```

### [ag_linear](ReturnArithmeticGroup.lean#L157)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a →
        H y b →
          H z c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c
```

### [ag_distrib](ReturnArithmeticGroup.lean#L182)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a z t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v t
```

### [ah_arithmetic](ReturnArithmeticLaws.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
            Q o ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e o ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
                    Q o ↔
                  ∀ (x : X), Concise.NativeIncidencePlane.Origin Q x → x = o) ∧
                (∀ (a b : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
                        (∃ c,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c ∧
                                ∀ (d : X),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b d →
                                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d c) ∧
                          (∃ c,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c b a ∧
                                  ∀ (d : X),
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d b a →
                                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d c) ∧
                            ∃ c,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o a b c ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                      Q e o b a c ∧
                                    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c o ↔
                                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
                                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o) ∧
                                      ∀ (d : X),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                            Q e o a b d →
                                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d c) ∧
                  (∀ (a : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o e a a ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o a e a ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o o a o ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a o o ∧
                                (∃ b,
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e
                                        b ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                          Q e o a b ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                            Q e o b a ∧
                                          ∀ (c : X),
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                                Q e o a c →
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c b) ∧
                                  (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
                                    ∃ b,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e
                                          b ∧
                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
                                              Q e a b ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                Q e o a b e ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                  Q e o b a e ∧
                                                (∀ (z : X),
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                        Q e o a z e →
                                                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z
                                                        b) ∧
                                                  ∀ (z : X),
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                        Q e o z a e →
                                                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z
                                                        b)) ∧
                    (∀ (a b c x y u v : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o a b c →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o b x y →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o c x u →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a y v →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) ∧
                      (∀ (a x y z u v t : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o a x u →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a y v →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o a z t →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v t) ∧
                        (∀ (a b c x u v t : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a x u →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o b x v →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                      Q e o c x t →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v t) ∧
                          (∀ (a b c x y z : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                  Q e o a x →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                    Q e o b y →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                        Q e o c z) ∧
                            (∀ (a b c x y z : X),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                    Q e o a x →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                      Q e o b y →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                        Q e o a b c →
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                          Q e o y x z →
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                          Q e o c z) ∧
                              ∃ i j,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                    Q e o i j ∧
                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j
```

### [ap_divide](ReturnArithmeticLinear.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
          ∃ t,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o t a b
```

### [ap_add](ReturnArithmeticLinear.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x t a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y t b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o z t c
```

### [ap_swap](ReturnArithmeticLinear.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y x b
```

### [aq_read](ReturnArithmeticMeasure.lean#L44)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [aq_comm](ReturnArithmeticMeasure.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a c
```

### [aq_star](ReturnArithmeticMeasure.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y x b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b
```

### [aq_star_zero](ReturnArithmeticMeasure.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o)
```

### [aq_live](ReturnArithmeticMeasure.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c o
```

### [aq_gram](ReturnArithmeticMeasure.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y t : X} {D M P : X → X → Prop} {q r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y x d →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a b r →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o c d s →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                    Q e o x y q t ↔
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q r o ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o t r s)
```

### [aq_unique](ReturnArithmeticMeasure.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q t' q' : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
          Q e o x y q' t' →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q q' ∧
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t t'
```

### [aq_swap](ReturnArithmeticMeasure.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o y x q t
```

### [aq_laws](ReturnArithmeticMeasure.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o q q ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o t t ∧
            (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x y o) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q e ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x y o)
```

### [aq_domain](ReturnArithmeticMeasure.lean#L135)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y y b →
        (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o ↔
          ∃ q t,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                Q e o x y q t ∧
              (∀ (i j : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                      Q e o x y i j →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i q ∧
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q j t) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                      Q e o q q ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                        Q e o t t ∧
                      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o x y o) ∧
                        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q e ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o x y o))
```

### [aq_diagonal](ReturnArithmeticMeasure.lean#L157)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
          Q e o x x o e
```

### [aq_quad](ReturnArithmeticMeasure.lean#L163)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j k x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i j k →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a i x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b j y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o c k z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o x y z
```

### [aq_second](ReturnArithmeticMeasure.lean#L175)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b c l m x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o y x b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o l m →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o l x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o m b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y u c
```

### [aq_norm](ReturnArithmeticMeasure.lean#L184)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b l m x u : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o l x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o l m →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o l m n →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o n a b →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o u u b
```

### [aq_scale](ReturnArithmeticMeasure.lean#L194)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o l x y u t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o l x u →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q l o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
            Q e o x y q t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
            Q e o u y q t
```

### [aq_rescaling](ReturnArithmeticMeasure.lean#L214)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o l m x y u v t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o l x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o m y v →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q l o →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q m o →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                Q e o x y q t ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                Q e o u v q t)
```

### [aq_projection](ReturnArithmeticMeasure.lean#L232)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x x a →
        ∃ k u v i j,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o k y u ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u v x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o v y o ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o v u o ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                      Q e o u v o ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                        Q e o u u i ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                          Q e o v v j ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j a ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o t a i ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o q a j
```

### [aq_spread](ReturnArithmeticMeasure.lean#L277)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y : X} {D M P : X → X → Prop} {q r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y x d →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a b r →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o c d s →
                ((∃ t,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                      Q e o x y q t) ↔
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q r o ∧
                    ∃ j,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o q r j ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q j s r)
```

### [aq_null](ReturnArithmeticMeasure.lean#L300)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o v v o →
      Concise.NativeIncidencePlane.Origin Q v
```

### [aq_nonnull](ReturnArithmeticMeasure.lean#L306)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o → ¬Concise.NativeIncidencePlane.Origin Q x
```

### [aq_range](ReturnArithmeticMeasure.lean#L311)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ((∃ q t,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
          Q e o x y q t) ↔
      ¬Concise.NativeIncidencePlane.Origin Q x ∧ ¬Concise.NativeIncidencePlane.Origin Q y)
```

### [aq_zero](ReturnArithmeticMeasure.lean#L327)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q o ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y)
```

### [au_exists](ReturnArithmeticModels.lean#L37)

```lean
∃ X Q e K L,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
      K
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
        L (Concise.ContactInput.rows Q))
```

### [au_recorded](ReturnArithmeticModels.lean#L45)

```lean
∀ {Z : Prop},
  (∃ X Q e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    Z
```

### [au_alias](ReturnArithmeticModels.lean#L55)

```lean
∃ X Q e K L,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
        K
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          L (Concise.ContactInput.rows Q)) ∧
      (∀ (b z : X) (N : X → X → Prop),
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
              Q b z N) ∧
        ∀ (b : X) (U V : X → X → X → Prop),
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
              Q b U V
```

### [au_failure](ReturnArithmeticModels.lean#L63)

```lean
∃ X Q e o f M D,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_partial
      Q e o f M D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q ∧
      (∃ P,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_phase
            Q e P) ∧
        ¬Concise.ContactInput.rows Q ∧
          (∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
                ¬Concise.ContactInput.rows R ∧
                  ∀ (a : Y) (U V : Y → Y → Y → Prop),
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
                        R a U V) ∧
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

### [an_group](ReturnArithmeticNegation.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
      Q o
```

### [an_swap](ReturnArithmeticNegation.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y x z
```

### [an_unique](ReturnArithmeticNegation.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x z o →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [an_axis](ReturnArithmeticNegation.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e n ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q n o
```

### [an_left](ReturnArithmeticNegation.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o n x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o)
```

### [an_right](ReturnArithmeticNegation.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x n y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o)
```

### [an_order_two](ReturnArithmeticNegation.lean#L91)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a a e →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e a ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o
```

### [an_contact](ReturnArithmeticNegation.lean#L103)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o → Q e e ∨ Q n e
```

### [an_nonisotropic](ReturnArithmeticNegation.lean#L112)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Q x t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q x x →
        False
```

### [an_forbidden](ReturnArithmeticNegation.lean#L123)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a c o → Q x c → Q x b → False
```

### [an_pythagoras](ReturnArithmeticNegation.lean#L131)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a f x →
        Concise.NativeIncidencePlane.Same Q e x a ∧ Concise.NativeIncidencePlane.Same Q f x f
```

### [an_not_two](ReturnArithmeticNegation.lean#L143)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e o
```

### [an_distinct](ReturnArithmeticNegation.lean#L151)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e n
```

### [an_self](ReturnArithmeticNegation.lean#L155)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o n n
```

### [an_map](ReturnArithmeticNegation.lean#L166)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_map
      Q o
```

### [an_fixed](ReturnArithmeticNegation.lean#L181)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [an_center](ReturnArithmeticNegation.lean#L195)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_center
      Q
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_neg
        Q o)
```

### [an_opposite](ReturnArithmeticNegation.lean#L204)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
        Q x y
```

### [an_bridge](ReturnArithmeticNegation.lean#L209)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M G P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q G →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
        G x a → G y b → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o
```

### [an_square_inverse](ReturnArithmeticNegation.lean#L215)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i j e
```

### [an_no_real_root](ReturnArithmeticNegation.lean#L228)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o i i
```

### [an_sum_axis](ReturnArithmeticNegation.lean#L257)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e j →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [an_skew](ReturnArithmeticNegation.lean#L265)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o i j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o
```

### [an_simultaneous](ReturnArithmeticNegation.lean#L292)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o i j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i)
```

### [an_twice](ReturnArithmeticNegation.lean#L319)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y z : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i y z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x z o
```

### [an_exact](ReturnArithmeticNegation.lean#L324)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y z u v : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i y u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o i u v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i v z →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z ∧
                  (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∧
                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u ∧
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x v)
```

### [an_quarter](ReturnArithmeticNegation.lean#L342)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      ∃ i j,
        have H :=
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i;
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q H H ∧
          H e i ∧
            H i n ∧
              H n j ∧
                H j e ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e n ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                          Q e o i j ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
                              Q i j ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
                                Q e i j ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o j i e ∧
                                (∀ (x y u : X),
                                    H x y →
                                      H y u →
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u
                                          o) ∧
                                  ∀ (x y u v z : X),
                                    H x y →
                                      H y u →
                                        H u v →
                                          H v z →
                                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z ∧
                                              (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∧
                                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u ∧
                                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x v)
```

### [an_flip](ReturnArithmeticNegation.lean#L369)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
          Q o e e ↔
        ¬Q e e) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o)
            o)
          Q ∧
        (∀ (x y z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                  Q o)
                x y z ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z) ∧
          ∀ (G : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                  Q o)
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                  Q o)
                G ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q G
```

### [an_from_rows](ReturnArithmeticNegation.lean#L412)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o n i j H,
      Concise.NativeIncidencePlane.Origin Q o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e o ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e n ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o e e ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o n n ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_center
                      Q
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_neg
                        Q o) ∧
                    (∀ (x y : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o n x y ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o) ∧
                      (∀ (a b : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o a n b ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o)) ∧
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                              Q o e e ↔
                            ¬Q e e) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                  Q o)
                                o)
                              Q ∧
                            (∀ (G : X → X → Prop),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                      Q o)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                                      Q o)
                                    G ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q G) ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                                  Q H H ∧
                                H e i ∧
                                  H i n ∧
                                    H n j ∧
                                      H j e ∧
                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                              Q e o i j ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i
                                                j o ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                  Q e o i i n ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                    Q e o i j e ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                      Q e o j i e ∧
                                                    (∀ (x y u : X),
                                                        H x y →
                                                          H y u →
                                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                                              Q x u o) ∧
                                                      ∀ (x y u v z : X),
                                                        H x y →
                                                          H y u →
                                                            H u v →
                                                              H v z →
                                                                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                    Q x z ∧
                                                                  (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                        Q x o →
                                                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                          Q x y ∧
                                                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                            Q x u ∧
                                                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                            Q x v)
```

### [ra_step](ReturnArithmeticOrigin.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [ra_axis](ReturnArithmeticOrigin.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [ra_part](ReturnArithmeticOrigin.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [ra_local](ReturnArithmeticOrigin.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Q x e →
        ∃ a V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [ra_pin](ReturnArithmeticOrigin.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    M x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [ra_joint](ReturnArithmeticOrigin.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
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

### [ra_miss](ReturnArithmeticOrigin.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬∃ k, Q e k ∧ Q o k
```

### [ra_fixed](ReturnArithmeticOrigin.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
      Q o
```

### [ra_alone](ReturnArithmeticOrigin.lean#L93)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Q o x → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o
```

### [ra_origin](ReturnArithmeticOrigin.lean#L109)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o
```

### [rt_incoming](ReturnArithmeticPeriod.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      M k o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k ∧
          Q k e ∧
            ∀ (a : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                Q a e → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k a
```

### [rt_contact](ReturnArithmeticPeriod.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e k →
        Q k e →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q A A ∧
            (∀ {x u v : X}, A x u → B x v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) ∧
              ∀ {x y z : X}, A x y → A y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [rt_return](ReturnArithmeticPeriod.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  H H)
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  H H) ∧
              (∀ {x y z : X},
                  H x y →
                    H y z →
                      ∀ {a b : X}, J x a → J a b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z b) ∧
                ∀ {x y u v z : X},
                  H x y → H y u → H u v → H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [rt_free](ReturnArithmeticPeriod.lean#L91)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e k →
        A x y →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e k
```

### [rt_loop](ReturnArithmeticPeriod.lean#L107)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e k →
        Q k e →
          A x y →
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ Q e e)
```

### [rt_cycle](ReturnArithmeticPeriod.lean#L118)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    M k o →
      ∃ H J i j,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q H J ∧
          H e i ∧
            H i k ∧
              H k j ∧
                H j e ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                      Q
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                        H H)
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                        H H) ∧
                    (∀ (x y z : X),
                        H x y →
                          H y z →
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z ↔ Q e e)) ∧
                      (∀ (x y z a b : X),
                          H x y →
                            H y z → J x a → J a b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z b) ∧
                        ∀ (x y u v z : X),
                          H x y →
                            H y u → H u v → H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [rt_exact](ReturnArithmeticPeriod.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k x y z u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            ¬Q e e →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                H x y →
                  H y u →
                    H u v →
                      H v z →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∧
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u ∧
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x v ∧
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [rt_decide](ReturnArithmeticPeriod.lean#L149)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Q e e ∨ ¬Q e e
```

### [rt_periods](ReturnArithmeticPeriod.lean#L157)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o H J i k j,
      Concise.NativeIncidencePlane.Origin Q o ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q H J ∧
          Q k e ∧
            H e i ∧
              H i k ∧
                H k j ∧
                  H j e ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                        Q
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                          H H)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                          H H) ∧
                      (∀ (x y u v z : X),
                          H x y →
                            H y u → H u v → H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∧
                        ((Q e e ∧
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e k ∧
                              ∀ (x y z : X),
                                H x y → H y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∨
                          ¬Q e e ∧
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e k ∧
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j ∧
                                ∀ (x y u v z : X),
                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                                    H x y →
                                      H y u →
                                        H u v →
                                          H v z →
                                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∧
                                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u ∧
                                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x v ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z)
```

### [am_null](ReturnArithmeticProduct.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e o
```

### [am_is_zero](ReturnArithmeticProduct.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidencePlane.Origin Q x ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [am_fixed_zero](ReturnArithmeticProduct.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x y →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o)
```

### [am_closed](ReturnArithmeticProduct.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [am_zero](ReturnArithmeticProduct.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [am_zero_right](ReturnArithmeticProduct.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a o o
```

### [am_compose](ReturnArithmeticProduct.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o c x z
```

### [am_assoc](ReturnArithmeticProduct.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o c x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a y v →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [am_cancel](ReturnArithmeticProduct.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)
```

### [am_reverse](ReturnArithmeticProduct.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o b a e
```

### [am_inverse_iff](ReturnArithmeticProduct.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
        Q e a b ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b e)
```

### [am_inverse](ReturnArithmeticProduct.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        ∃ b,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
                  Q e a b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o a b e ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o b a e ∧
                    (∀ (z : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o a z e →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z b) ∧
                      ∀ (z : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o z a e →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z b
```

### [ap_value](ReturnArithmeticReading.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [ap_sep](ReturnArithmeticReading.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        Concise.NativeIncidencePlane.Same Q e a b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [ap_unique](ReturnArithmeticReading.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [ap_compat](ReturnArithmeticReading.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o u v b
```

### [ap_zero](ReturnArithmeticReading.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o o x o
```

### [ap_null](ReturnArithmeticReading.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q y →
      ∀ (x : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y o
```

### [ap_equal](ReturnArithmeticReading.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o z y a →
          Concise.NativeIncidencePlane.Same Q y x z
```

### [ap_change](ReturnArithmeticReading.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidencePlane.Same Q y z x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o z y a
```

### [ap_linear](ReturnArithmeticReading.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b x z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b a c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o z y c
```

### [au_chain_iff](ReturnArithmeticRegister.lean#L39)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
        K L Z W →
      (W ↔ Z)
```

### [au_register](ReturnArithmeticRegister.lean#L44)

```lean
∀ (Z : Prop),
  Z →
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          G E U V →
        ∀ (T : Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              U V Z T →
            T
```

### [au_chain_extend](ReturnArithmeticRegister.lean#L50)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
        K L Z W →
      (W ↔ Z) ∧
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              K L Z
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                K W) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                K W ↔
              Z)) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              K L Z
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                L W) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                L W ↔
              Z)
```

### [au_chain_return](ReturnArithmeticRegister.lean#L58)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    ∀ (T : Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
          K L
          (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
                G E U V →
              ∀ (Z W : Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                    U V Z W →
                  (W ↔ Z))
          T →
        T
```

### [au_both](ReturnArithmeticRegister.lean#L65)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
        K
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          L Z) ↔
      Z)
```

### [au_strength](ReturnArithmeticRegister.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    Concise.ContactInput.rows Q ∧ Z
```

### [au_return](ReturnArithmeticRegister.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          Q e K L ∧
        ∀ (T : Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              K L
              (Concise.ContactInput.rows Q ∧
                (Concise.ContactInput.rows Q ↔
                    ∃ a U V,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
                        Q a U V) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_fixed
                      Q e K L ∧
                    ∀ (Z W : Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                          K L Z W →
                        (W ↔ Z))
              T →
            T
```

### [ar_sym](ReturnArithmeticRotate.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Q x y ↔ Q y x)
```

### [ar_roll](ReturnArithmeticRotate.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a y →
        Q x e → Q y e
```

### [ar_rotate](ReturnArithmeticRotate.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a y →
        (Q x e ↔ Q y e)
```

### [ar_right](ReturnArithmeticRotate.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x a u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o y b v →
          (Q u y ↔ Q x v)
```

### [rs_step](ReturnArithmeticShift.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [rs_active](ReturnArithmeticShift.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        ¬Concise.NativeIncidencePlane.Origin Q a →
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q H J ∧
              H e a
```

### [rs_back](ReturnArithmeticShift.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
        Q f e
```

### [rs_line](ReturnArithmeticShift.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f x ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [rs_turns](ReturnArithmeticShift.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        ∃ b V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
```

### [rs_same](ReturnArithmeticShift.lean#L123)

```lean
∀ {X : Type} (Q : X → X → Prop),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
    Q (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q)
```

### [rs_pair](ReturnArithmeticShift.lean#L127)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q H
```

### [rs_move](ReturnArithmeticShift.lean#L132)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        ∃ H,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
              Q H ∧
            H o x
```

### [rs_aligned](ReturnArithmeticShift.lean#L146)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        N o o → N x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [rs_spread](ReturnArithmeticShift.lean#L166)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        N o o →
          N x y →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
              ∀ (a b : X),
                N a b →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                    Concise.NativeIncidencePlane.Radial Q a x
```

### [rs_rigid](ReturnArithmeticShift.lean#L183)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        N o o → N e e → N x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rs_normal](ReturnArithmeticShift.lean#L201)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        ∃ H,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
              Q H ∧
            ∀ (x y : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  H N x y →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rs_reflect](ReturnArithmeticShift.lean#L224)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N
```

### [rs_axis](ReturnArithmeticShift.lean#L237)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      M x u →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e u)
```

### [rs_agree](ReturnArithmeticShift.lean#L252)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      M x u →
        M y v →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)
```

### [rsl_nf](ReturnArithmeticSlides.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q f
```

### [rsl_orbit](ReturnArithmeticSlides.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      ¬Concise.NativeIncidencePlane.Origin Q y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
          ∃ U V,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q U V ∧
              U x y
```

### [rsl_read](ReturnArithmeticSlides.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X} {H J : X → X → Prop},
  (∀ (i j : X), Q i j → Q j i) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H a b → Concise.NativeIncidencePlane.Same Q a x y → Concise.NativeIncidencePlane.Same Q b x y
```

### [rsl_reverse](ReturnArithmeticSlides.lean#L57)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q y x
```

### [rsl_perp](ReturnArithmeticSlides.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      ∃ k,
        ¬Concise.NativeIncidencePlane.Origin Q k ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q k x
```

### [rsl_test](ReturnArithmeticSlides.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      ∀ (x : X),
        (∃ t, Concise.NativeIncidencePlane.Radial Q k t ∧ Q x t) ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q k x
```

### [rsl_move](ReturnArithmeticSlides.lean#L87)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X), ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q T ∧ T o x
```

### [rsl_join](ReturnArithmeticSlides.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X), ∃ k, ¬Concise.NativeIncidencePlane.Origin Q k ∧ Concise.NativeIncidencePlane.Same Q k x y
```

### [rsl_reverse_line](ReturnArithmeticSlides.lean#L102)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e x ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x
```

### [rsl_detect](ReturnArithmeticSlides.lean#L117)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q k t) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Detects
        Q f k
```

### [rsl_meet](ReturnArithmeticSlides.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q k t) →
        Q u f → ∀ (x : X), ∃ b, Q b f ∧ Concise.NativeIncidencePlane.Same Q k x b
```

### [rsl_fixed](ReturnArithmeticSlides.lean#L153)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N →
      N o e → Q x f → N x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → False
```

### [rsl_slide](ReturnArithmeticSlides.lean#L168)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N →
      N o e → N u v → Q u f → Q v f → Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q f N
```

### [rsl_unit](ReturnArithmeticSlides.lean#L189)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ N, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q f N ∧ N o e
```

### [rsl_axis](ReturnArithmeticSlides.lean#L222)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidencePlane.Same Q k o a →
          ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
```

### [rsl_begin](ReturnArithmeticSlides.lean#L246)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidencePlane.Same Q k o a →
        ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
```

### [ra_slides](ReturnArithmeticSlides.lean#L263)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides Q
```

### [am_star](ReturnArithmeticStar.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [am_star_one](ReturnArithmeticStar.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
    Q e o e e
```

### [am_star_zero](ReturnArithmeticStar.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
    Q e o o o
```

### [am_star_rev](ReturnArithmeticStar.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o b a
```

### [am_star_axis](ReturnArithmeticStar.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [am_star_congr](ReturnArithmeticStar.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o b y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [am_star_total](ReturnArithmeticStar.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ∃ b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o a b ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o b a ∧
              ∀ (c : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o a c →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c b
```

### [am_star_move](ReturnArithmeticStar.lean#L78)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a x →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o x y
```

### [am_adjoint](ReturnArithmeticStar.lean#L87)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b y v →
          (Q u y ↔ Q x v)
```

### [am_character](ReturnArithmeticStar.lean#L100)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b ↔
        ∀ (x u : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a x u →
            (Q u e ↔ Q x b))
```

### [am_anti](ReturnArithmeticStar.lean#L112)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o b v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o v u t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o c t
```

### [am_skew_witness](ReturnArithmeticStar.lean#L124)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ i j,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o i j ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j
```

### [au_fixed](ReturnArithmeticTables.lean#L37)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [au_solution](ReturnArithmeticTables.lean#L43)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [au_transfer](ReturnArithmeticTables.lean#L47)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {N : X → X → Prop} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_fixed
        Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_fixed
        N e K L
```

### [au_edges](ReturnArithmeticTables.lean#L53)

```lean
∀ {X : Type} {K : X → X → X → Prop} {x y : X} {L : X → X → X → Prop},
  (∀ (x y z : X), K x y z ↔ L x y z) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelEdges K x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelEdges L x y
```

### [au_links](ReturnArithmeticTables.lean#L58)

```lean
∀ {X : Type} {K L : X → X → X → Prop},
  (∀ (x y z : X), K x y z ↔ L x y z) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K)
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        L)
```

### [au_pair](ReturnArithmeticTables.lean#L62)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ (x y z : X),
        K x y z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o x y z) →
      (∀ (x y z : X),
          L x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o x y z) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                Q o)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                L) ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                L) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                Q o)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
```

### [au_criterion](ReturnArithmeticTables.lean#L75)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_fixed
      Q e K L
```

### [au_build](ReturnArithmeticTables.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
        Q e o)
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o)
```

### [au_iff](ReturnArithmeticTables.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q ↔
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
        Q e K L
```

### [au_ready](ReturnArithmeticTables.lean#L99)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record_ready
        K e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record_ready
        L e
```

### [av_root](ReturnArithmeticVertical.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i x y u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        D e u →
          D i v →
            H u v →
              H x y →
                D x a →
                  D y b →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o i a b
```

### [av_linear](ReturnArithmeticVertical.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      D x b →
        D y c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c
```

### [av_vertical](ReturnArithmeticVertical.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      D x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a y
```

### [av_contact](ReturnArithmeticVertical.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f y →
        (Q x y ↔ Q a b)
```

### [av_axis](ReturnArithmeticVertical.lean#L89)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    D x y →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o y f x)
```

### [av_aligned](ReturnArithmeticVertical.lean#L103)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x
```

### [av_unique](ReturnArithmeticVertical.lean#L108)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f y →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)
```

### [av_read](ReturnArithmeticVertical.lean#L118)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidencePlane.Same Q e z a ∧ Concise.NativeIncidencePlane.Same Q f z x
```

### [av_test](ReturnArithmeticVertical.lean#L132)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Same Q k x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k t → (Q x t ↔ Q y t)
```

### [av_project](ReturnArithmeticVertical.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e t → (Q z t ↔ Q a t)
```

### [av_second](ReturnArithmeticVertical.lean#L142)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o t f y →
            (Q z y ↔ Q b t)
```

### [av_coordinates](ReturnArithmeticVertical.lean#L149)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (z : X),
      ∃ a b x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o b f x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z
```

### [av_separate](ReturnArithmeticVertical.lean#L161)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates Q e f
```

### [av_same](ReturnArithmeticVertical.lean#L171)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c y u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o d f y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c →
                (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z u ↔
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c ∧
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b d)
```

