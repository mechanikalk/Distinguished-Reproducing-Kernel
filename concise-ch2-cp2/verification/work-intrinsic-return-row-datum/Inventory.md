# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| transport | 87 | 42 |
| motion | 150 | 83 |
| reflection | 92 | 36 |
| cyclic | 139 | 74 |
| indexed | 2,246 | 1,775 |
| criterion | 2,270 | 1,792 |
| calibrated | 2,457 | 1,945 |
| faces | 2,357 | 1,875 |
| record | 2,286 | 1,803 |
| fold | 2,433 | 1,917 |
| inhabited | 10,788 | 8,344 |
| models | 11,092 | 8,585 |
| globalrecord | 10,789 | 8,345 |
| pure | 2,540 | 2,006 |
| alllocal | 11,219 | 8,692 |
| direct | 2,540 | 2,006 |
| cumulative | 12,805 | 9,983 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [rw_pair](ReturnRowAcross.lean#L38)

```lean
∀ {X : Type} {Q H J : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        R
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
          F H)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
          F J)
```

### [rw_bridge](ReturnRowAcross.lean#L44)

```lean
∀ {X : Type} {Q D : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R R
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
          F D)
```

### [rw_shift](ReturnRowAcross.lean#L50)

```lean
∀ {X : Type} {Q M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
        Q M →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
        R
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
          F M)
```

### [rw_displace](ReturnRowAcross.lean#L57)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E f' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F f f' →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
            Q e f M →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
            R E f'
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F M)
```

### [rw_twice](ReturnRowAcross.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {H : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {x' y' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F x x' →
      F y y' →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            H H x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F H)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F H)
            x' y'
```

### [rw_cycle](ReturnRowAcross.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e a : X} {H J P : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E a' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F a a' →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_path
            P
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              H H)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              J J)
            e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_path
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F P)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F H)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F H))
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F J)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F J))
            E a'
```

### [rw_compare](ReturnRowAcross.lean#L87)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D P : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_grid
            Q e o D P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_grid
            R E O
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F D)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
              F P)
```

### [rw_across](ReturnRowAcross.lean#L107)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E O f' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F o O →
        F f f' →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
              Q e o f M D P →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
              R E O f'
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F M)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F D)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_push
                F P)
```

### [rw_transfer](ReturnRowAcross.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          Q e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          R E
```

### [rw_invariant](ReturnRowAcross.lean#L120)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          Q e ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          R E)
```

### [rw_axis_codes](ReturnRowAxis.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [rw_axis_codes_of_cover](ReturnRowAxis.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {A : X → Prop},
  (∀ (x : X), ∃ y, Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∧ A y) →
    (∀ {x y : X},
        A x →
          A y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_axis_codes
        Q e
```

### [rw_axis_codes_bridge](ReturnRowAxis.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_axis_codes
        Q e →
      ∃ Z R L E,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R L ∧
          L e E ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
              R E
```

### [rw_axis_iff](ReturnRowAxis.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q e →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_axis_codes
        Q e)
```

### [rw_local_answer](ReturnRowAxis.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_axis_codes
        Q e
```

### [rw_present](ReturnRowAxis.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L) ↔
    ∃ Z R G E,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∧
        G e E ∧
          ∃ K L,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
              R E K L
```

### [rw_grid](ReturnRowBase.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [rw_step](ReturnRowBase.lean#L44)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [rw_marked](ReturnRowBase.lean#L50)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
```

### [rw_at](ReturnRowBase.lean#L54)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [rw_align](ReturnRowBase.lean#L57)

```lean
∀ {X : Type} {Q : X → X → Prop} {e a : X},
  Concise.NativeIncidencePlane.Radial Q e a →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [rw_exact](ReturnRowBase.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e a : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
      Q e →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidencePlane.Radial Q e a
```

### [rw_weaken](ReturnRowBase.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ws_step
      Q e f M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
      Q e f M
```

### [rw_strengthen](ReturnRowBase.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
      Q e →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
        Q e f M →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ws_step
        Q e f M
```

### [rw_of](ReturnRowBase.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
      Q e o f M D →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_phase
        Q e P →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
        Q e o f M D P
```

### [rw_base](ReturnRowBase.lean#L91)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.cpx_base
        Q e o M
```

### [rw_restore](ReturnRowBase.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
        Q e o f M D
```

### [rw_fixed](ReturnRowBase.lean#L123)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
      Q e o f M D ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e ∧
      ∃ P,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P
```

### [rw_pointed](ReturnRowBase.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
        Q e K L) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e
```

### [rw_opposite](ReturnRowDual.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F x E →
      F y I →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
            Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
            R E I
```

### [rw_other_across](ReturnRowDual.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
        Q)
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
        R)
      F
```

### [rw_dual](ReturnRowDual.lean#L56)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
          Q)
        e K L ∧
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
              Q)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              L) ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              L) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
              Q)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K))
```

### [rw_same_solution](ReturnRowDual.lean#L83)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {D : X → X → Prop} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        D e K L
```

### [rw_fibre](ReturnRowDual.lean#L91)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {D : X → X → Prop} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        D e K L ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
            Q))
```

### [rw_twice_other](ReturnRowDual.lean#L103)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
            Q) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
            Q))
        Q
```

### [rw_symmetries](ReturnRowDual.lean#L124)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {D : X → X → Prop} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
          Q)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
          Q)
        D ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D)
```

### [rw_indexed](ReturnRowIndex.lean#L38)

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [rw_separated](ReturnRowIndex.lean#L42)

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [rw_codes](ReturnRowIndex.lean#L46)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q
```

### [rw_construct](ReturnRowIndex.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_separated
        Q
```

### [rw_representation](ReturnRowIndex.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_separated
        Q)
```

### [rw_compose](ReturnRowIndex.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {Z : Type}
  {U' : Z → Z → Prop} {V' : Y → Z → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R U' V' →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q U' fun x u => ∃ y, F x y ∧ V' y u
```

### [rw_indices](ReturnRowIndex.lean#L102)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        R →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q
```

### [rw_index_of_frame](ReturnRowIndex.lean#L115)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
      Q
```

### [rows](ReturnRowInput.lean#L8)

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [rw_global](ReturnRowJoint.lean#L38)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.rows Q →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
        Q e o M →
      ∀ (A B : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
            Q A B →
          ∀ (x y u v : X),
            A x u →
              B y v →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ent_same
                  Q x y u v
```

### [rw_with_frame](ReturnRowJoint.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∃ f D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
        Q e o f M D) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
        Q e o M ∧
      Concise.ContactInput.rows Q
```

### [rw_any](ReturnRowJoint.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_partial
      Q e o f M D →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
        Q e o f M D ↔
      Concise.ContactInput.rows Q)
```

### [rw_joint](ReturnRowJoint.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q ↔
    Concise.ContactInput.rows Q ∧
      ∃ e o M,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
          Q e o M
```

### [rw_across_frame](ReturnRowJoint.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    ∀ {M' D' : Y → Y → Prop},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_partial
          R E O I M' D' →
        (Concise.ContactInput.rows Q ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
            R E O I M' D')
```

### [rw_recover](ReturnRowJoint.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
      Q e o M →
    (Concise.ContactInput.rows Q ↔
      ∃ K L,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
          Q e K L)
```

### [rw_line](ReturnRowLiteral.lean#L37)

```lean
∀ {X : Type} {Q : X → X → Prop} {k x : X},
  (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k x ∨ ¬∃ z, Q k z ∧ Q x z) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k x
```

### [rw_column](ReturnRowLiteral.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x : X},
  (∀ (x y : X), Q x y → Q y x) → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b → (Q x a ↔ Q x b)
```

### [rw_same](ReturnRowLiteral.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {k x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    ((∀ (w : X),
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k w ∨ ¬∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) ↔
      Concise.NativeIncidencePlane.Same Q k x y)
```

### [rw_pair_literal](ReturnRowLiteral.lean#L59)

```lean
∀ {X : Type} {Q H : X → X → Prop},
  ((∀ (x : X), ∃ y, H x y) ∧
      (∀ (y : X), ∃ x, H x y) ∧
        ∀ {x y : X},
          H x y →
            ∀ (k : X),
              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k x ∨ ¬∃ z, Q k z ∧ Q x z) ↔
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k y ∨ ¬∃ z, Q k z ∧ Q y z) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
      Q H
```

### [rw_hit](ReturnRowLiteral.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {k u t : X},
  (∀ (x y : X), Q x y → Q y x) →
    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k t ∨ ¬∃ z, Q k z ∧ Q t z) →
      Q u t → ∃ t, Concise.NativeIncidencePlane.Radial Q k t ∧ Q u t
```

### [rw_literal](ReturnRowLiteral.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q ↔
    ∃ e,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q e
```

### [rw_natural](ReturnRowLiteral.lean#L109)

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    (Concise.ContactInput.rows Q ↔ Concise.ContactInput.rows R)
```

### [rw_comparison](ReturnRowLiteral.lean#L120)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q ↔
    ∃ e,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          Q e ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
          Q e
```

### [rw_exists](ReturnRowModels.lean#L39)

```lean
∃ X Q e K L,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
      Q e K L ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
        K
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          L
          (Concise.ContactInput.rows Q ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
              Q))
```

### [rw_recorded](ReturnRowModels.lean#L48)

```lean
∀ {Z : Prop},
  (∃ X Q e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    Z
```

### [rw_alias](ReturnRowModels.lean#L58)

```lean
∃ Y R E O I M D a U V,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pt_endpoints
      R E O I M D ∧
    Concise.ContactInput.rows R ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
          R ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
            R a U V ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
              U
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                V (Concise.ContactInput.rows R)) ∧
            (∀ (b z : Y) (N : Y → Y → Prop),
                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
                    R b z N) ∧
              ∀ (b : Y) (K L : Y → Y → Y → Prop),
                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                    R b K L
```

### [rw_failure](ReturnRowModels.lean#L75)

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
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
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

### [rw_touch](ReturnRowRead.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {D P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_grid
      Q e o D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
        Q x t → Q y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rw_moving](ReturnRowRead.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
        Q e
```

### [rw_excluded](ReturnRowRead.lean#L57)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e a → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o
```

### [rw_pair_congr](ReturnRowRead.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {A B : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
      Q A B →
    A x u →
      A y v →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [rw_faithful](ReturnRowRead.lean#L100)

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
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) ∧
                ∀ (x y z : X), B x z → J y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rw_cyclic](ReturnRowRead.lean#L121)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.phl_read
      Q e P
```

### [rw_motion](ReturnRowRecovery.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
          Q e ∧
        (∀ (A B : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q A B →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q A B) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.phl_read
            Q e P
```

### [rw_calibrated](ReturnRowRecovery.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
      Q e o M →
    Concise.ContactInput.rows Q →
      ∃ f D K L,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_marked
            Q e o f M D ∧
          (∀ (P : X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_phase
                  Q e P →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_grid
                  Q e o D P) ∧
            (∀ (A C : X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                    Q A C →
                  ∀ (x y u v : X),
                    A x u →
                      C y v →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ent_same
                          Q x y u v) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                  Q e K L ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                      Q)
                    e K L ∧
                  (∀ (R : X → X → Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                          R e K L ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R Q ∨
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                              Q)) ∧
                    (∀ (a b : X),
                        Concise.NativeIncidencePlane.Radial Q e a →
                          Concise.NativeIncidencePlane.Radial Q e b →
                            (∃ z,
                                Concise.NativeIncidencePlane.Radial Q e z ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_add
                                      Q e o M a b z ∧
                                    ∀ (t : X),
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_add
                                          Q e o M a b t →
                                        t = z) ∧
                              (∃ z,
                                  Concise.NativeIncidencePlane.Radial Q e z ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                        Q e o a b z ∧
                                      ∀ (t : X),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                            Q e o a b t →
                                          t = z) ∧
                                ∃ z,
                                  Concise.NativeIncidencePlane.Radial Q e z ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_sub
                                        Q e o M a b z ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_add
                                          Q e o M z b a ∧
                                        ∀ (t : X),
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_sub
                                              Q e o M a b t →
                                            t = z) ∧
                      (∀ (a : X),
                          Concise.NativeIncidencePlane.Radial Q e a →
                            a ≠ o →
                              ∃ b,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
                                    Q e a b ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                      Q e o a b e ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                        Q e o b a e ∧
                                      (∀ (z : X),
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                              Q e o a z e →
                                            z = b) ∧
                                        ∀ (z : X),
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_mul
                                              Q e o z a e →
                                            z = b) ∧
                        ∃ H i n j,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                              Q H H ∧
                            H e i ∧
                              H i n ∧
                                H n j ∧
                                  H j e ∧
                                    e ≠ n ∧
                                      i ≠ j ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_star
                                            Q e o e e ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_star
                                              Q e o i j ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
                                                Q i j ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
                                                  Q e i j ∧
                                                (∀ {x y z : X},
                                                    H x y →
                                                      H y z →
                                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_opposite
                                                          Q x z) ∧
                                                  ∀ (x y u v : X),
                                                    H x u →
                                                      H y v →
                                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ent_same
                                                          Q x y u v
```

### [rw_recovery](ReturnRowRecovery.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q ↔
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
              Q)
            e K L ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                  Q) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                    Q))
                Q ∧
              (∀ (D : X → X → Prop),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                        Q)
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                        Q)
                      D ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D) ∧
                (∀ (D : X → X → Prop),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
                        D e K L ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q ∨
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                            Q)) ∧
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                            Q)
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L) ∨
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                            Q)
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)) ∧
                    ∀ (T : Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                          K L
                          ((Concise.ContactInput.rows Q ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
                                Q) ∧
                            (Concise.ContactInput.rows
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                                    Q) ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                                    Q)) ∧
                              (Concise.ContactInput.phase Q ↔
                                  Concise.ContactInput.rows Q ∧
                                    ∃ a z N,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
                                        Q a z N) ∧
                                ((∃ U V,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
                                        Q e U V) ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                                        Q e ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_axis_codes
                                        Q e) ∧
                                  (∀ (D : X → X → Prop),
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
                                          D e K L ↔
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q ∨
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mg_other
                                              Q)) ∧
                                    ∀ (P R : Prop),
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                          K L P R →
                                        (R ↔ P))
                          T →
                        T
```

### [rw_motion_fixed](ReturnRowReflect.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x z : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ {a : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
            ∃ H J,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
            Q M N →
          M e e → M x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [rw_motion_other](ReturnRowReflect.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o y v : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ {a : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
            ∃ H J,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
            Q M N →
          M e e → N y v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v
```

### [rw_motion_return](ReturnRowReflect.lean#L89)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M N : X → X → Prop},
  (∀ {a : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q H J ∧
              H e a) →
    (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
          Q M N →
        M a e →
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q H J ∧
              H e a
```

### [rw_motion_reflect](ReturnRowReflect.lean#L113)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ {a : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
            ∃ H J,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
            Q M N →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q M N
```

### [rw_axes](ReturnRowReflect.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_grid
      Q e o D P →
    ∀ {a : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q H J ∧
              H e a
```

### [rw_outside](ReturnRowReflect.lean#L136)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [rw_reflection](ReturnRowReflect.lean#L144)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q e →
    ∀ (H J : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J
```

### [rw_record_tables](ReturnRowRegister.lean#L37)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record_ready
        K e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record_ready
        L e
```

### [rw_chain_iff](ReturnRowRegister.lean#L54)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
        K L Z W →
      (W ↔ Z)
```

### [rw_register](ReturnRowRegister.lean#L59)

```lean
∀ (Z : Prop),
  Z →
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          G E U V →
        ∀ (T : Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              U V Z T →
            T
```

### [rw_chain_extend](ReturnRowRegister.lean#L65)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z W : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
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

### [rw_chain_return](ReturnRowRegister.lean#L73)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    ∀ (T : Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
          K L
          (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
                G E U V →
              ∀ (Z W : Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                    U V Z W →
                  (W ↔ Z))
          T →
        T
```

### [rw_both](ReturnRowRegister.lean#L80)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Z : Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
        K
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          L Z) ↔
      Z)
```

### [rw_strength](ReturnRowRegister.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    (Concise.ContactInput.rows Q ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
          Q) ∧
      Z
```

### [rw_solution](ReturnRowSolution.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [rw_split](ReturnRowSolution.lean#L45)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
      Q e K L ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
        Q e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L
```

### [rw_via_frame](ReturnRowSolution.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      ∀ {N' : Y → Y → Prop},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
            R E O N' →
          Concise.ContactInput.datum R →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
                Q e ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
                Q
```

### [rw_read](ReturnRowSolution.lean#L55)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q
```

### [rw_pull](ReturnRowSolution.lean#L69)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E : Y} {L : X → X → X → Prop} {C' D' : Y → Y → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          R E C' D' →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_carry
            F K C' →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_carry
              F L D' →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
              Q e K L
```

### [rw_on](ReturnRowSolution.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
            Q e →
          ∃ K L C' D',
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
                Q e K L ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                  R E C' D' ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_carry
                    F K C' ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ir_carry
                    F L D'
```

### [rw_sym](ReturnRowSolution.lean#L91)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q e →
    ∀ (x y : X), Q x y → Q y x
```

### [rw_solve](ReturnRowSolution.lean#L95)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
      Q e →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q →
      ∃ K L,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
          Q e K L
```

### [rw_answer](ReturnRowSolution.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L) ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_at
        Q e ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q
```

### [rw_answer_iff](ReturnRowSolution.lean#L104)

```lean
∀ {X : Type} {Q : X → X → Prop},
  (∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
        Q e K L) ↔
    Concise.ContactInput.rows Q ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_indexed
        Q
```

### [rw_bridge_iff](ReturnRowSolution.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      ((∃ K L,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
            Q e K L) ↔
        ∃ C' D',
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_solution
            R E C' D')
```

