# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| arithmetic | 483 | 369 |
| order | 531 | 412 |
| fixed | 499 | 382 |
| parts | 494 | 378 |
| count | 529 | 409 |
| powers | 569 | 448 |
| measure | 526 | 406 |
| ball | 575 | 448 |
| logic | 513 | 385 |
| unit | 501 | 373 |
| calibration | 624 | 495 |
| return | 663 | 512 |
| comparison | 589 | 421 |
| inhabited | 11,162 | 8,683 |
| pure | 771 | 618 |
| alllocal | 11,303 | 8,817 |
| direct | 771 | 618 |
| cumulative | 13,353 | 10,496 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [rball](ReturnOrderBall.lean#L40)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [rball_closed](ReturnOrderBall.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop
```

### [rball_rows](ReturnOrderBall.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o y
```

### [rball_origin](ReturnOrderBall.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
      Q e o o
```

### [rball_factor](ReturnOrderBall.lean#L57)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o t e ∨
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o a e →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o t a b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o b e
```

### [rball_contract](ReturnOrderBall.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball_closed
      Q e o
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o)
```

### [rball_cross](ReturnOrderBall.lean#L78)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c d x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y x d →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o c d z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                Q e o z e
```

### [rball_avoid](ReturnOrderBall.lean#L91)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o y →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y e
```

### [rball_test](ReturnOrderBall.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o x ∨
        ∃ t u,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
              Q e o t ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                  Q e o t e ∨
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t e) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o t x u ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x u e
```

### [rball_greatest](ReturnOrderBall.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball_closed
        Q e o S →
      (∀ {x y : X},
          S x →
            S y →
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x y e) →
        S x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
            Q e o x
```

### [rball_pole](ReturnOrderBall.lean#L120)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o x y z →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y e)
```

### [rball_pole_iff](ReturnOrderBall.lean#L129)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
        Q e o x y o ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y e)
```

### [rball_radial](ReturnOrderBall.lean#L138)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o x ↔
      ∀ (t u : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
            Q e o t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                Q e o t e ∨
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o t x u →
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                  Q e o x u o)
```

### [rball_regular](ReturnOrderBall.lean#L151)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o y →
        (∀ (z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o x y z →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o) ∧
          ∀ (z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o x y z →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ∧
                ∃ a b c,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                      Q e o x y a ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
                          Q e o b c ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o c z e ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o z c e
```

### [rball_nonzero](ReturnOrderBall.lean#L170)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ t,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
          Q e o t ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o
```

### [rball_from_rows](ReturnOrderBall.lean#L184)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
            Q e o o ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                Q e o e ∧
            (∃ t,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                    Q e o t ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball_closed
                  Q e o
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                    Q e o) ∧
                (∀ (x y : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                        Q e o x →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                          Q e o y →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o x y e) ∧
                  (∀ (S : X → Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball_closed
                          Q e o S →
                        (∀ (x y : X),
                            S x →
                              S y →
                                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                    Q e o x y e) →
                          ∀ (x : X),
                            S x →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                                Q e o x) ∧
                    (∀ (x y : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                            Q e o x y o ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o x y e) ∧
                      ∀ (x : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                            Q e o x ↔
                          ∀ (t u : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                                Q e o t →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                    Q e o t e ∨
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t e →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o t x u →
                                  ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                                      Q e o x u o
```

### [ro_real_square](ReturnOrderBase.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [ro_positive](ReturnOrderBase.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [ro_less](ReturnOrderBase.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [rbit_read](ReturnOrderBits.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → X → Prop → X → Prop
```

### [rbit_classify](ReturnOrderBits.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o x x x ↔
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∨
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e)
```

### [rbit_zero](ReturnOrderBits.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z o
```

### [rbit_one](ReturnOrderBits.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {Z : Prop},
  Z →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
      Q e o Z e
```

### [rbit_decide](ReturnOrderBits.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      Z ∨ ¬Z
```

### [rbit_iff](ReturnOrderBits.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ((∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
          Q e o Z x) ↔
      Z ∨ ¬Z)
```

### [rbit_shift](ReturnOrderBits.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      (W ↔ Z) →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
            Q e o W y
```

### [rbit_product](ReturnOrderBits.lean#L74)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
          Q e o W y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
            Q e o (Z ∧ W) a
```

### [rbit_union](ReturnOrderBits.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
          Q e o W y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a z b →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
                Q e o (Z ∨ W) z
```

### [rbit_binary](ReturnOrderBits.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
          Q e o W y →
        ∃ a b z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o x y a ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y b ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a z b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
                    Q e o (Z ∧ W) a ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
                    Q e o (Z ∨ W) z
```

### [rret_calibrate](ReturnOrderCalibration.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b b d →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b d u →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o a e e u ↔
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o a e e u ↔
                (∀ (x y z : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o a x y z ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                        Q e o x y z) ∧
                  ∀ (x y z : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                        Q e o a x y z ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                        Q e o x y z)
```

### [rret_from_rows](ReturnOrderCalibration.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P b c d u,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o b b d ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o b d u ∧
                (∀ (a : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o a e e u ↔
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) ∧
                  (∀ (a : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                          Q e o a →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
                          ∃ N,
                            (Q e e ∧
                                  N =
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                        Q e o a) ∨
                                ¬Q e e ∧
                                  N =
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                        Q e o a)) ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                                    N e o f M D P ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                      N e o a ∧
                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow N a o ∧
                                      ∀ (x y z : X),
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                              Q e o a x y z ↔
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                              N e o a x y z) ∧
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                              Q e o a x y z ↔
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                              N e o a x y z)) ∧
                    ∀ (a : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                          Q e o a e e u ↔
                        (∀ (x y z : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                Q e o a x y z ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                                Q e o x y z) ∧
                          ∀ (x y z : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                Q e o a x y z ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                                Q e o x y z
```

### [ro_proper](ReturnOrderCone.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∧
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o
```

### [ro_rise](ReturnOrderCone.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
            Q e o c
```

### [ro_times](ReturnOrderCone.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
            Q e o c
```

### [ro_cases](ReturnOrderCone.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∨
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o
```

### [ro_pos_transfer](ReturnOrderCone.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
          Q e o b
```

### [ro_trichotomy](ReturnOrderCone.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
            Q e o a ∨
          ∃ b,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
                Q e o b ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o
```

### [ro_difference](ReturnOrderCone.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o c c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o b b
```

### [ro_back](ReturnOrderCone.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c d a
```

### [rc_count](ReturnOrderCount.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [rc_null](ReturnOrderCount.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X},
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o a
```

### [rc_zero](ReturnOrderCount.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
    Q e o o
```

### [rc_succ](ReturnOrderCount.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o a →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o b
```

### [rc_induct](ReturnOrderCount.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o x →
    ∀ (S : X → Prop),
      (∀ (a : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o → S a) →
        (∀ (a b : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o a →
              S a → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b → S b) →
          S x
```

### [rc_cases](ReturnOrderCount.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o a →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
      ∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
            Q e o x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e a
```

### [rc_move](ReturnOrderCount.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o b
```

### [rc_one](ReturnOrderCount.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o e
```

### [rc_self](ReturnOrderCount.lean#L74)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a a
```

### [rc_axis](ReturnOrderCount.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [rc_injective](ReturnOrderCount.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [rc_successor](ReturnOrderCount.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      ∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
            Q e o x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e x ∧
            ∀ (b y : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e y →
                (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ↔
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y)
```

### [rc_add_step](ReturnOrderCount.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x a y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y e z)
```

### [rc_mul_step](ReturnOrderCount.lean#L106)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x a y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x b z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y x z)
```

### [rc_add](ReturnOrderCount.lean#L116)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
            Q e o z
```

### [rc_mul](ReturnOrderCount.lean#L127)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
            Q e o z
```

### [rc_add_zero](ReturnOrderCount.lean#L136)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x a y ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y)
```

### [rc_mul_zero](ReturnOrderCount.lean#L142)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x a y ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o)
```

### [rc_total](ReturnOrderCount.lean#L147)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        (∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ∧
                ∀ (u : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y u →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z) ∧
          ∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o x y z ∧
                ∀ (u : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o x y u →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z
```

### [rc_distance](ReturnOrderCount.lean#L159)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        ∃ d,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
              Q e o d ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x d y ∨
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x)
```

### [rc_induction](ReturnOrderCount.lean#L179)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o x →
    ∀ (S : X → Prop),
      (∀ (a b : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b → S a → S b) →
        S o →
          (∀ (a b : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                  Q e o a →
                S a → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b → S b) →
            S x
```

### [rc_from_rows](ReturnOrderCount.lean#L187)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o,
      Concise.NativeIncidencePlane.Origin Q o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
              Q e o o ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o e ∧
              (∀ (a b : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                      Q e o a →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                        Q e o b) ∧
                (∀ (a : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                        Q e o a →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                          Q e o a a ∧
                        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
                            ∃ x,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                  Q e o x ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e a) ∧
                          ∃ y,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                Q e o y ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e y ∧
                                ∀ (b z : X),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e z →
                                    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z)) ∧
                  (∀ (x y : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                          Q e o x →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                            Q e o y →
                          (∃ z,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                  Q e o z ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ∧
                                  ∀ (u : X),
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y u →
                                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z) ∧
                            (∃ z,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                    Q e o z ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                      Q e o x y z ∧
                                    ∀ (u : X),
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                          Q e o x y u →
                                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z) ∧
                              ∃ d,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                    Q e o d ∧
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x d y ∨
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x)) ∧
                    ∀ (S : X → Prop),
                      (∀ (a : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o → S a) →
                        (∀ (a b : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                Q e o a →
                              S a →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b → S b) →
                          ∀ (x : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                Q e o x →
                              S x
```

### [roc_nonnegative](ReturnOrderCounting.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a
```

### [roc_live](ReturnOrderCounting.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o
```

### [roc_next](ReturnOrderCounting.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o a b
```

### [roc_gap](ReturnOrderCounting.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o x y ↔
          ∃ d,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o d ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d o ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x d y)
```

### [roc_discrete](ReturnOrderCounting.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e z →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o x y ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y ∨
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                Q e o z y)
```

### [rgc_eval](ReturnOrderExponent.lean#L40)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [rgc_partner](ReturnOrderExponent.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [rgc_unique](ReturnOrderExponent.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
        Q e o a x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
          Q e o a x y t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [rgc_partner_unique](ReturnOrderExponent.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
        Q e o a x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
          Q e o a x y t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

### [rgc_total](ReturnOrderExponent.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      ∀ (x y : X),
        (∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                Q e o a x y z ∧
              ∀ (t : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                    Q e o a x y t →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
          ∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                Q e o a x y z ∧
              ∀ (t : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                    Q e o a x y t →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z
```

### [rgc_unit](ReturnOrderExponent.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
            Q e o a x y e ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
            Q e o a x y e
```

### [rgc_level](ReturnOrderExponent.lean#L87)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e v u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o u a z →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e v o)
```

### [rgc_zero](ReturnOrderExponent.lean#L93)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
          Q e o a x y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o x y t →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o)
```

### [rgc_partner_zero](ReturnOrderExponent.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
          Q e o a x y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
            Q e o x y t →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t o)
```

### [rgc_links](ReturnOrderExponent.lean#L112)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                Q e o a))
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                Q e o)) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                Q e o a))
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                Q e o))
```

### [rgc_shift](ReturnOrderExponent.lean#L153)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e a →
        ((∃ u,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e v u ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                Q e o u a z) ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
            Q e o v z)
```

### [rgc_third](ReturnOrderExponent.lean#L163)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e a →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
              Q e o a x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
              Q e o x y z) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
              Q e o a x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o x y z)
```

### [rgc_mark](ReturnOrderExponent.lean#L179)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e v →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
          Q e o a e e z ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o v a z)
```

### [rgc_faithful](ReturnOrderExponent.lean#L188)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
        Q e o a e e y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
          Q e o b e e z →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)
```

### [rgc_cubic_iff](ReturnOrderExponent.lean#L194)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ((∀ (x y z : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
            Q e o a x y z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o x y z) ↔
      ∃ b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e a)
```

### [rgc_from_rows](ReturnOrderExponent.lean#L207)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        (∀ (a : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o a →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
                (∀ (x y : X),
                    (∃ z,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                            Q e o a x y z ∧
                          ∀ (t : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                Q e o a x y t →
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                      ∃ z,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                            Q e o a x y z ∧
                          ∀ (t : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                Q e o a x y t →
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                          Q e o a))
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                          Q e o)) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                          Q e o a))
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                          Q e o))) ∧
          (∀ (a b y z : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o a e e y →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                    Q e o b e e z →
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)) ∧
            ∀ (a : X),
              (∀ (x y z : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                      Q e o a x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                      Q e o x y z) ↔
                ∃ b,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e a
```

### [rgc_linear](ReturnOrderExponent.lean#L225)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
            Q e o e))
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o)) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
              Q e o e))
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o)) ∧
        ∃ b,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                Q e o e e e b ∧
              ∀ (z : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                    Q e o e e z →
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b z
```

### [rpow_vanish](ReturnOrderFaithful.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [rpow_unit](ReturnOrderFaithful.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o e a e
```

### [rpow_positive](ReturnOrderFaithful.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
          Q e o y
```

### [rpow_above](ReturnOrderFaithful.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o e y
```

### [rpow_increasing](ReturnOrderFaithful.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x b z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o a b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o y z
```

### [rpow_reflect](ReturnOrderFaithful.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x b z →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)
```

### [rpow_faithful](ReturnOrderFaithful.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x b z →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)
```

### [rpow_readings](ReturnOrderFaithful.lean#L103)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o x,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e x ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
            Q e o x ∧
          (∀ (a : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                  Q e o a →
                ∃ y,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                      Q e o x a y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                        Q e o y ∧
                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o) ∧
            ∀ (a b y z : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                  Q e o x a y →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                    Q e o x b z →
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                        Q e o y z ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                        Q e o a b)
```

### [ro_subfield](ReturnOrderField.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o y y →
        (∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o z z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z) ∧
          (∃ z,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o z z ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z x) ∧
            (∃ z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o z z ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o x y z) ∧
              (¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
                ∃ z,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                      Q e o z z ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o x z e ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o z x e)
```

### [ro_root](ReturnOrderField.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      ∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
            Q e o x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o x x a ∧
            ∀ (y : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                  Q e o y →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o y y a →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y x
```

### [ro_no_full](ReturnOrderField.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬S o →
      (∀ {a b : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a a b →
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o → S b) →
        (∀ {a b c : X},
            S a → S b → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c → S c) →
          False
```

### [ro_from_rows](ReturnOrderField.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o o e ∧
          (∀ (x : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
                ∃ y,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o y y x) ∧
            (∀ (x : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                    Q e o x ↔
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∨
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                      Q e o o x) ∧
              (∀ (x : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                      Q e o x →
                    ∃ y,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                          Q e o y ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o y y x ∧
                          ∀ (z : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                                Q e o z →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o z z x →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y) ∧
                (∀ (x y : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                        Q e o x x →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                          Q e o y y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                              Q e o x y ∨
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                              Q e o y x) ∧
                  (∀ (x y : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                          Q e o x y →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
                    (∀ (x y z : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                            Q e o x y →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                              Q e o y z →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                              Q e o x z) ∧
                      (∀ (x y : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                              Q e o x x →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                Q e o x y →
                              ∃ z,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                    Q e o z z ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                      Q e o x z ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                      Q e o z y) ∧
                        (∀ (a x y u v : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x u →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a y v →
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                    Q e o x y ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                    Q e o u v)) ∧
                          (∀ (a x y u v : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
                                  Q e o a →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o a x u →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                      Q e o a y v →
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                        Q e o x y ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                        Q e o u v)) ∧
                            ∀ (S : X → Prop),
                              ¬S o →
                                (∀ {a : X},
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                        Q e o a a →
                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
                                        S a ∨
                                          ∃ b,
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                                Q e o b b ∧
                                              S b ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                                  Q a b o) →
                                  (∀ {a b c : X},
                                      S a →
                                        S b →
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b
                                              c →
                                            S c) →
                                    (∀ {a b c : X},
                                        S a →
                                          S b →
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                                Q e o a b c →
                                              S c) →
                                      ∀ (x : X),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                            Q e o x x →
                                          (S x ↔
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
                                              Q e o x)
```

### [rbit_flip](ReturnOrderLogic.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
        Q e o Z x →
      ∃ y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y e ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
            Q e o (¬Z) y
```

### [rbit_agree](ReturnOrderLogic.lean#L46)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e x : X} {L : X → X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
        K Z x ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
        L Z x)
```

### [rbit_limit](ReturnOrderLogic.lean#L53)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    ((∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
            K Z x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
            L Z x) ↔
      Z ∨ ¬Z)
```

### [rbit_from_rows](ReturnOrderLogic.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          Q e K L ∧
        (∀ (Z : Prop) (x : X),
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                  K Z x ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
                  Q e o Z x) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                  L Z x ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
                  Q e o Z x)) ∧
          (∀ (Z : Prop),
              (∃ x,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                      K Z x ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                      L Z x) ↔
                Z ∨ ¬Z) ∧
            (∀ (Z : Prop) (x : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                    K Z x →
                  ∃ y,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y e ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                        L (¬Z) y) ∧
              ∀ (Z W : Prop) (x y : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                    K Z x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                      L W y →
                    ∃ a b z,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o x y a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y b ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a z b ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                K (Z ∧ W) a ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                  L (Z ∧ W) a ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                    K (Z ∨ W) z ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                    L (Z ∨ W) z
```

### [rmark_unit](ReturnOrderMark.lean#L37)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e x : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
          K x ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e) ∧
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
          L x ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e)
```

### [rmark_shared](ReturnOrderMark.lean#L51)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e a : X} {N : X → X → Prop} {L U' : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          N a K U' ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
          N a U' K →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e ∧
        Concise.NativeIncidenceDiagram.LocalBook.SameRow N e a
```

### [rmark_axis](ReturnOrderMark.lean#L58)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e a : X} {N : X → X → Prop} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
        N a K L →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e ∧
        Concise.NativeIncidenceDiagram.LocalBook.SameRow N e a ∧
          ∃ o,
            Concise.NativeIncidencePlane.Origin Q o ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent N Q ∨
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent N
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
                    Q o))
```

### [rm_realize](ReturnOrderMeasure.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e →
          ∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o z z e ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                Q e o z e q t
```

### [rm_bounds](ReturnOrderMeasure.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o q ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o t
```

### [rm_endpoints](ReturnOrderMeasure.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
        Q e o x y q t →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o q e ↔
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o x y o) ∧
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o t e ↔
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y)
```

### [rm_null](ReturnOrderMeasure.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y : X} {D M P : X → X → Prop} {r s : X},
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
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q r o →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q s o ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [rm_compare](ReturnOrderMeasure.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o j : X} {D M P : X → X → Prop} {r s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q s j r →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o j →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q s r ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q j o) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o s r ↔
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q j o)
```

### [rm_cauchy](ReturnOrderMeasure.lean#L110)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y : X} {D M P : X → X → Prop} {r s : X},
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
                (∃ j,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                        Q e o j ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q s j r) ∧
                  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q s r ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                        Q e o s r ↔
                      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y)
```

### [rm_range](ReturnOrderMeasure.lean#L139)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ((∃ x y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
          Q e o x y q t) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o q ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
            Q e o t ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e)
```

### [rord_exists](ReturnOrderModels.lean#L40)

```lean
∃ X Q e o K L,
  Concise.ContactInput.rows Q ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
        Q e K L ∧
      (∀ (x y : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
              Q e o x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e y →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o) ∧
        (∃ x,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                Q e o x ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o e))
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                    Q e o e))
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  L) ∧
              ∃ b,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                      Q e o e e e b ∧
                    ∀ (z : X), K e e z → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b z
```

### [ro_norm_sum](ReturnOrderNorm.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o y y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x x a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o y y b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o i j →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o i j e →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o i y u →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o j y v →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u z →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x v t →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                Q e o z t ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o z t c
```

### [ro_add](ReturnOrderNorm.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
            Q e o c
```

### [ro_diag](ReturnOrderNorm.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a
```

### [rnum_at](ReturnOrderNumerals.lean#L41)

```lean
{X : Type} → (X → X → Prop) → X → X → Nat → X → Prop
```

### [rnum_zero](ReturnOrderNumerals.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
    Q e o 0 o
```

### [rnum_step](ReturnOrderNumerals.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
      Q e o n x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n.succ y
```

### [rnum_one](ReturnOrderNumerals.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
      Q e o 1 e
```

### [rnum_count](ReturnOrderNumerals.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
      Q e o n x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o x
```

### [rnum_cover](ReturnOrderNumerals.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o x →
    ∃ n,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n x
```

### [rnum_total](ReturnOrderNumerals.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (n : Nat),
      ∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n x
```

### [rnum_move](ReturnOrderNumerals.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n x →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y
```

### [rnum_unique](ReturnOrderNumerals.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rnum_live](ReturnOrderNumerals.lean#L89)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n.succ x →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o
```

### [rnum_faithful](ReturnOrderNumerals.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → m = n
```

### [rnum_same](ReturnOrderNumerals.lean#L112)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ m = n)
```

### [rnum_add](ReturnOrderNumerals.lean#L121)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
            Q e o (m + n) z
```

### [rnum_mul](ReturnOrderNumerals.lean#L131)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
            Q e o (m * n) z
```

### [rnum_add_iff](ReturnOrderNumerals.lean#L142)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
            Q e o (m + n) z)
```

### [rnum_mul_iff](ReturnOrderNumerals.lean#L150)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
            Q e o (m * n) z)
```

### [rnum_gap](ReturnOrderNumerals.lean#L159)

```lean
∀ {m n : Nat}, m < n ↔ ∃ k, m + k.succ = n
```

### [rnum_less](ReturnOrderNumerals.lean#L173)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {m n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o m x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
          Q e o n y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o x y ↔
          m < n)
```

### [rnum_characteristic](ReturnOrderNumerals.lean#L188)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n x →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ↔ n = 0)
```

### [rnum_regular](ReturnOrderNumerals.lean#L192)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {n : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
        Q e o n.succ x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x y z →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o)
```

### [rnum_generated](ReturnOrderNumerals.lean#L198)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o x ↔
        ∃ n,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
              Q e o n x ∧
            ∀ (m : Nat),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                  Q e o m x →
                m = n
```

### [rnum_represent](ReturnOrderNumerals.lean#L207)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (n : Nat),
      ∃ x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
            Q e o n x ∧
          ∀ (y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                Q e o n y ↔
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y x
```

### [rnum_from_rows](ReturnOrderNumerals.lean#L215)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o,
      Concise.NativeIncidencePlane.Origin Q o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
              Q e o 0 o ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                Q e o 1 e ∧
              (∀ (n : Nat),
                  ∃ x,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                        Q e o n x ∧
                      ∀ (y : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                            Q e o n y ↔
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y x) ∧
                (∀ (x : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                        Q e o x ↔
                      ∃ n,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                            Q e o n x ∧
                          ∀ (m : Nat),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                                Q e o m x →
                              m = n) ∧
                  (∀ (n : Nat) (x : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                          Q e o n x →
                        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ↔ n = 0)) ∧
                    (∀ (n : Nat) (x y z : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                            Q e o n.succ x →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o x y z →
                            (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o ↔
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o)) ∧
                      ∀ (m n : Nat) (x y : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                            Q e o m x →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                              Q e o n y →
                            (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ m = n) ∧
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                    Q e o x y ↔
                                  m < n) ∧
                                (∀ (z : X),
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                                        Q e o (m + n) z) ∧
                                  ∀ (z : X),
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                        Q e o x y z ↔
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rnum_at
                                        Q e o (m * n) z
```

### [ri_double](ReturnOrderParts.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e a →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x x y)
```

### [ri_two_live](ReturnOrderParts.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o
```

### [ri_half_unique](ReturnOrderParts.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [ri_half](ReturnOrderParts.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      ∃ u,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e u ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u x
```

### [ri_mean](ReturnOrderParts.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x y →
      ∃ u s,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o u u ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u s
```

### [ri_residual](ReturnOrderParts.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u t : X} {D M P : X → X → Prop} {s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o u u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u s →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x →
              ∃ r,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o t r ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q t r o
```

### [ri_unturn](ReturnOrderParts.lean#L98)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i t : X} {D M P : X → X → Prop} {n r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o t r →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q t r o →
            ∃ v,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o v v ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i v t
```

### [ri_split](ReturnOrderParts.lean#L116)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
          ∃ u v t,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o u u ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o v v ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o i v t ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x
```

### [ri_reflect](ReturnOrderParts.lean#L128)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y u v t : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o u u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o v v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i v t →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y t u
```

### [ri_recover](ReturnOrderParts.lean#L144)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y u v t : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o u u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o v v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o i v t →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x →
                  (∃ s,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u s ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s) ∧
                    ∃ b d,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v v b ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o i b d ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x
```

### [ri_pin](ReturnOrderParts.lean#L161)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y u v : X} {D M P : X → X → Prop} {n p q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        ((∃ s,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u s ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s) ∧
            ∃ b d,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v v b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o i b d ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x) →
          ((∃ s,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p p s ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s) ∧
              ∃ b d,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q q b ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o i b d ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x) →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u p ∧
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v q
```

### [ri_formula](ReturnOrderParts.lean#L175)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y u v : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o x y →
          ((Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o u u ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o v v ∧
                ∃ t,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o i v t ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x) ↔
            (∃ s,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u u s ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y s) ∧
              ∃ b d,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v v b ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o i b d ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y d x)
```

### [ri_parts](ReturnOrderParts.lean#L192)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
          ∃ u v t,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o u u ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                  Q e o v v ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o i v t ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x ∧
                    ∀ (p q r : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                          Q e o p p →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                            Q e o q q →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o i q r →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p r x →
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p u ∧
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q v
```

### [ri_from_rows](ReturnOrderParts.lean#L205)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P n i j,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i i n ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o i j ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j ∧
                  ∀ (x : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
                      ∃ u v t,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                            Q e o u u ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                              Q e o v v ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                Q e o i v t ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t x ∧
                                ∀ (p q r : X),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                      Q e o p p →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                                        Q e o q q →
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                          Q e o i q r →
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p r
                                            x →
                                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p u ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q q v
```

### [rpow_at](ReturnOrderPower.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [rpow_null](ReturnOrderPower.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y
```

### [rpow_zero](ReturnOrderPower.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
      Q e o x o e
```

### [rpow_succ](ReturnOrderPower.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
      Q e o x a y →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x b z
```

### [rpow_induct](ReturnOrderPower.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
      Q e o x a y →
    ∀ (R : X → X → Prop),
      (∀ (b u : X),
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u e → R b u) →
        (∀ (b c u v : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                Q e o x b u →
              R b u →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o x u v →
                    R c v) →
          R a y
```

### [rpow_cases](ReturnOrderPower.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
      Q e o x a y →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∧
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y e ∨
      ∃ b u,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x b u ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e a ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o x u y
```

### [rpow_count](ReturnOrderPower.lean#L74)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
      Q e o x a y →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o a
```

### [rpow_axis](ReturnOrderPower.lean#L78)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [rpow_closed](ReturnOrderPower.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o y
```

### [rpow_base](ReturnOrderPower.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o t a y
```

### [rpow_move](ReturnOrderPower.lean#L93)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o t b z
```

### [rpow_zero_iff](ReturnOrderPower.lean#L102)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x a y ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y e)
```

### [rpow_congr](ReturnOrderPower.lean#L110)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o t b z →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x t →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [rpow_unique](ReturnOrderPower.lean#L122)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a z →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [rpow_total](ReturnOrderPower.lean#L126)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o a →
        ∃ y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                Q e o x a y ∧
              ∀ (z : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                    Q e o x a z →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y
```

### [rpow_domain](ReturnOrderPower.lean#L139)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ((∃ y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a y) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o a)
```

### [rpow_step](ReturnOrderPower.lean#L149)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x b z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y z)
```

### [rpow_one](ReturnOrderPower.lean#L156)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x e x
```

### [rpow_add](ReturnOrderPower.lean#L161)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x z : X} {D M P : X → X → Prop} {p q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a p →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x b q →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o p q z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o x c z
```

### [rpow_add_iff](ReturnOrderPower.lean#L177)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x z : X} {D M P : X → X → Prop} {p q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a p →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x b q →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o x c z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o p q z)
```

### [rpow_mul](ReturnOrderPower.lean#L186)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x z : X} {D M P : X → X → Prop} {p : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a p →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o p b z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o x c z
```

### [rpow_mul_iff](ReturnOrderPower.lean#L197)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x z : X} {D M P : X → X → Prop} {p : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a p →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o x c z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o p b z)
```

### [rpow_product](ReturnOrderPower.lean#L207)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop} {p q r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
          Q e o x a p →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
            Q e o y a q →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
              Q e o z a r ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o p q r)
```

### [rpow_from_rows](ReturnOrderPower.lean#L234)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        (∀ (x a : X),
            (∃ y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                  Q e o x a y) ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                  Q e o a) ∧
          (∀ (x a : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                    Q e o a →
                  ∃ y,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                          Q e o x a y ∧
                        ∀ (z : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                              Q e o x a z →
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y) ∧
            (∀ (x a y : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                    Q e o x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                      Q e o x a y →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                      Q e o y) ∧
              (∀ (x a y t b z : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                      Q e o x a y →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x t →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                            Q e o t b z) ∧
                (∀ (x a y : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                            Q e o x a y ↔
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y e)) ∧
                  (∀ (x a y b z : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                          Q e o x a y →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a e b →
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                              Q e o x b z ↔
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o x y z)) ∧
                    (∀ (x a p b q c z : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                            Q e o x a p →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                              Q e o x b q →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                  Q e o x c z ↔
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o p q z)) ∧
                      (∀ (x a p b c z : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                              Q e o x a p →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                                Q e o b →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                  Q e o a b c →
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                    Q e o x c z ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                    Q e o p b z)) ∧
                        ∀ (x y z a p q r : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o x y z →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                Q e o x a p →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                  Q e o y a q →
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                                    Q e o z a r ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o p q r)
```

### [ro_zero](ReturnOrderProduct.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
    Q e o o
```

### [ro_unit](ReturnOrderProduct.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
      Q e o e
```

### [ro_self](ReturnOrderProduct.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a a
```

### [ro_transport](ReturnOrderProduct.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o b
```

### [ro_product](ReturnOrderProduct.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
            Q e o c
```

### [ro_inv_fixed](ReturnOrderProduct.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x y e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o y y
```

### [ro_quot](ReturnOrderProduct.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o c →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
              Q e o a
```

### [rbit_blank](ReturnOrderReading.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
            Q o)
          N →
      (Concise.NativeIncidencePlane.Origin N x ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [rbit_alias](ReturnOrderReading.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o o o x ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
          Q e o o o x
```

### [rbit_label](ReturnOrderReading.lean#L60)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K) ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
            Q o)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K) →
      (∀ {x : X}, Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e → K o o x) →
        (∀ {z y : X},
            K z z y →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z o →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y e) →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
              K Z x ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
              Q e o Z x)
```

### [rbit_both](ReturnOrderReading.lean#L73)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop} {Z : Prop},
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
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
              K Z x ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
              Q e o Z x) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
              L Z x ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rbit_read
              Q e o Z x)
```

### [rret_count](ReturnOrderReplay.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        N e o a
```

### [rret_power](ReturnOrderReplay.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        Q e o x a y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
        N e o x a y
```

### [rret_eval](ReturnOrderReplay.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y z : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
        Q e o a x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
        N e o a x y z
```

### [rret_partner](ReturnOrderReplay.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y z : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
        Q e o a x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
        N e o a x y z
```

### [rret_face](ReturnOrderReplay.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        (Q e e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                  Q e o a))) ∧
          (¬Q e e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o a)))
```

### [rret_replay](ReturnOrderReplay.lean#L68)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
        Q e o a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
        ∃ N,
          (Q e e ∧
                N =
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                      Q e o a) ∨
              ¬Q e e ∧
                N =
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                      Q e o a)) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                  N e o f M D P ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                    N e o a ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow N a o ∧
                    ∀ (x y z : X),
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                            Q e o a x y z ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                            N e o a x y z) ∧
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                            Q e o a x y z ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                            N e o a x y z)
```

### [rord_return](ReturnOrderReturn.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
            Q e K L ∧
          (∀ (x : X),
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
                    K x ↔
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e) ∧
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
                    L x ↔
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e)) ∧
            (∀ (x y : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o x x y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                    Q e o y) ∧
              (∀ (x y : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                      Q e o x →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e y →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                          Q e o x y ∧
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o) ∧
                (∀ (x a : X),
                    (∃ y,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpow_at
                          Q e o x a y) ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                          Q e o a) ∧
                  (∀ (q t : X),
                      (∃ x y,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.aq_read
                            Q e o x y q t) ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                            Q e o q ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                              Q e o t ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q q t e) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball_closed
                        Q e o
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                          Q e o) ∧
                      (∀ (x : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rball
                              Q e o x ↔
                            ∀ (t u : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
                                  Q e o t →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                                      Q e o t e ∨
                                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t e →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                      Q e o t x u →
                                    ¬L x u o) ∧
                        (∀ (Z : Prop),
                            (∃ x,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                    K Z x ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
                                    L Z x) ↔
                              Z ∨ ¬Z) ∧
                          ∀ (T : Prop),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                K L
                                (Concise.ContactInput.rows Q ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
                                      Q e K L ∧
                                    (∀ (a : X) (N : X → X → Prop) (U V : X → X → X → Prop) (x : X),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
                                            N a U V →
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
                                                U x ↔
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow N x a) ∧
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
                                                V x ↔
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow N x a)) ∧
                                      ∀ (Z W : Prop),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                            K L Z W →
                                          (W ↔ Z))
                                T →
                              T
```

### [rr_root](ReturnOrderRoots.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ∃ b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b b a
```

### [rr_square_product](ReturnOrderRoots.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o t t a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o u u b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o t u d →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o d d c
```

### [rr_square_star](ReturnOrderRoots.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o t t a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o t u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o u u b
```

### [rr_norm](ReturnOrderRoots.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a b c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o c
```

### [rr_square_split](ReturnOrderRoots.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a u t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o t t a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o u u a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t u ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q t u o
```

### [rr_sign](ReturnOrderRoots.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
          Q e o a ∨
        ∃ d,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
              Q e o d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a d o
```

### [ro_lt_rows](ReturnOrderStrict.lean#L36)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o x y →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o a b
```

### [ro_strict](ReturnOrderStrict.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o x y →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [ro_trans](ReturnOrderStrict.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
          Q e o y z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
          Q e o x z
```

### [ro_reverse](ReturnOrderStrict.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o x y →
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
          Q e o y x
```

### [ro_total](ReturnOrderStrict.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o y y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o x y ∨
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o y x
```

### [ro_pos_iff](ReturnOrderStrict.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o x ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
        Q e o o x)
```

### [ro_translate](ReturnOrderStrict.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
            Q e o u v)
```

### [ro_dilate](ReturnOrderStrict.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o x y ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o u v)
```

### [ro_nonnegative](ReturnOrderStrict.lean#L100)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_real_square
        Q e o x ↔
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
          Q e o o x)
```

### [ro_neg_square](ReturnOrderUnique.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x x a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o y y a
```

### [ro_force](ReturnOrderUnique.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬S o →
      (∀ {a : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o a a →
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
              S a ∨
                ∃ b,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                      Q e o b b ∧
                    S b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o) →
        (∀ {a b c : X},
            S a → S b → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c → S c) →
          (∀ {a b c : X},
              S a →
                S b →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o a b c →
                    S c) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                Q e o a a →
              (S a ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
                  Q e o a)
```

### [ro_half](ReturnOrderUnique.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
        Q e o a →
      ∃ b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_positive
            Q e o b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b b a
```

### [ro_dense](ReturnOrderUnique.lean#L78)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o x x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
          Q e o x y →
        ∃ z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o z z ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                Q e o x z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
                Q e o z y
```

