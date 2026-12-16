# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| transverse | 12 | 0 |
| input | 24 | 0 |
| turn | 162 | 93 |
| period | 159 | 92 |
| frame | 210 | 133 |
| comparison | 444 | 329 |
| interchange | 453 | 338 |
| selection | 494 | 372 |
| calculation | 510 | 382 |
| reference | 594 | 454 |
| tables | 1,060 | 847 |
| operators | 700 | 563 |
| return | 1,155 | 917 |
| obstruction | 1,083 | 854 |
| counter | 90 | 24 |
| models | 10,629 | 8,236 |
| pure | 1,164 | 922 |
| alllocal | 10,753 | 8,323 |
| direct | 1,164 | 922 |
| cumulative | 14,117 | 11,120 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [dc_erase](InterAlgebra.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_closed
      Q e o P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_grid
      Q e o P
```

### [dc_forget](InterAlgebra.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P
```

### [dc_ra_step](InterAlgebra.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [dc_ra_axis](InterAlgebra.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [dc_ra_origin](InterAlgebra.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o
```

### [dc_ra_joint](InterAlgebra.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_exact](InterAlgebra.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J
```

### [dc_am_one_live](InterAlgebra.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e o
```

### [dc_am_both](InterAlgebra.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_congr](InterAlgebra.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b y v →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [dc_am_move](InterAlgebra.lean#L99)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o b y v
```

### [dc_am_one_right](InterAlgebra.lean#L107)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a e a
```

### [dc_am_total](InterAlgebra.lean#L113)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_null](InterAlgebra.lean#L123)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e o
```

### [dc_am_is_zero](InterAlgebra.lean#L126)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    (Concise.NativeIncidencePlane.Origin Q x ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [dc_am_fixed_zero](InterAlgebra.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x y →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o)
```

### [dc_am_closed](InterAlgebra.lean#L134)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [dc_am_zero](InterAlgebra.lean#L140)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x y →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y o ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o)
```

### [dc_am_zero_right](InterAlgebra.lean#L148)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a o o
```

### [dc_am_compose](InterAlgebra.lean#L153)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_cancel](InterAlgebra.lean#L167)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)
```

### [dc_am_reverse](InterAlgebra.lean#L174)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o b a e
```

### [dc_am_inverse_iff](InterAlgebra.lean#L179)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ls_inverse
        Q e a b ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b e)
```

### [dc_am_inverse](InterAlgebra.lean#L183)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_star_rev](InterAlgebra.lean#L198)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o b a
```

### [dc_am_star_axis](InterAlgebra.lean#L204)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [dc_am_star_congr](InterAlgebra.lean#L210)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o b y →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [dc_am_star_total](InterAlgebra.lean#L218)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_am_star_move](InterAlgebra.lean#L230)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a x →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o x y
```

### [dc_am_adjoint](InterAlgebra.lean#L238)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b y v →
          (Q u y ↔ Q x v)
```

### [dc_am_character](InterAlgebra.lean#L251)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b ↔
        ∀ (x u : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o a x u →
            (Q u e ↔ Q x b))
```

### [dc_am_anti](InterAlgebra.lean#L263)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rs_step](InterAlgebra.lean#L276)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [dc_rs_active](InterAlgebra.lean#L280)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        ¬Concise.NativeIncidencePlane.Origin Q a →
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q H J ∧
              H e a
```

### [dc_rs_back](InterAlgebra.lean#L286)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
        Q f e
```

### [dc_rs_line](InterAlgebra.lean#L302)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f x ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [dc_rs_turns](InterAlgebra.lean#L338)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        ∃ b V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
```

### [dc_rs_pair](InterAlgebra.lean#L360)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q H
```

### [dc_rs_move](InterAlgebra.lean#L365)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      ∀ (x : X),
        ∃ H,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
              Q H ∧
            H o x
```

### [dc_rs_aligned](InterAlgebra.lean#L378)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        N o o → N x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [dc_rs_spread](InterAlgebra.lean#L396)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rs_rigid](InterAlgebra.lean#L411)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        N o o → N e e → N x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [dc_rs_normal](InterAlgebra.lean#L427)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rs_reflect](InterAlgebra.lean#L450)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
          Q N →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N
```

### [dc_rsl_nf](InterAlgebra.lean#L463)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q f
```

### [dc_rsl_orbit](InterAlgebra.lean#L466)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      ¬Concise.NativeIncidencePlane.Origin Q y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
          ∃ U V,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q U V ∧
              U x y
```

### [dc_rsl_reverse](InterAlgebra.lean#L476)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q y x
```

### [dc_rsl_perp](InterAlgebra.lean#L484)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X),
      ∃ k,
        ¬Concise.NativeIncidencePlane.Origin Q k ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q k x
```

### [dc_rsl_test](InterAlgebra.lean#L491)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      ∀ (x : X),
        (∃ t, Concise.NativeIncidencePlane.Radial Q k t ∧ Q x t) ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q k x
```

### [dc_rsl_move](InterAlgebra.lean#L506)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X), ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q T ∧ T o x
```

### [dc_rsl_join](InterAlgebra.lean#L511)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x y : X), ∃ k, ¬Concise.NativeIncidencePlane.Origin Q k ∧ Concise.NativeIncidencePlane.Same Q k x y
```

### [dc_rsl_reverse_line](InterAlgebra.lean#L519)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e x ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x
```

### [dc_rsl_detect](InterAlgebra.lean#L534)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q k t) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Detects
        Q f k
```

### [dc_rsl_meet](InterAlgebra.lean#L547)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q k t) →
        Q u f → ∀ (x : X), ∃ b, Q b f ∧ Concise.NativeIncidencePlane.Same Q k x b
```

### [dc_rsl_fixed](InterAlgebra.lean#L570)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N →
      N o e → Q x f → N x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → False
```

### [dc_rsl_slide](InterAlgebra.lean#L584)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N →
      N o e → N u v → Q u f → Q v f → Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q f N
```

### [dc_rsl_unit](InterAlgebra.lean#L605)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∃ N, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q f N ∧ N o e
```

### [dc_rsl_axis](InterAlgebra.lean#L636)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidencePlane.Same Q k o a →
          ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
```

### [dc_rsl_begin](InterAlgebra.lean#L660)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidencePlane.Same Q k o a →
        ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
```

### [dc_ra_slides](InterAlgebra.lean#L676)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides Q
```

### [dc_af_orbit](InterAlgebra.lean#L684)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q H J ∧
              H a b
```

### [dc_af_change](InterAlgebra.lean#L696)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          ∀ (x y : X), Concise.NativeIncidencePlane.Same Q b x y ↔ Concise.NativeIncidencePlane.Same Q a x y
```

### [dc_af_back](InterAlgebra.lean#L709)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q b a
```

### [dc_af_shorten](InterAlgebra.lean#L717)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q u a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q u b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b
```

### [dc_af_separate](InterAlgebra.lean#L743)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates Q a b
```

### [dc_af_foot](InterAlgebra.lean#L756)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X), ∃ v, Concise.NativeIncidencePlane.Same Q f o v ∧ Concise.NativeIncidencePlane.Same Q e x v
```

### [dc_af_live](InterAlgebra.lean#L776)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q f
```

### [dc_af_cross](InterAlgebra.lean#L779)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q e f
```

### [dc_af_partner](InterAlgebra.lean#L790)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      ∃ l,
        ¬Concise.NativeIncidencePlane.Origin Q l ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q k l ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q k l
```

### [dc_ra_four](InterAlgebra.lean#L810)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four Q
```

### [dc_ag_rows](InterAlgebra.lean#L839)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z c →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c)
```

### [dc_ag_group](InterAlgebra.lean#L844)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four Q →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
          Q o
```

### [dc_ag_classify](InterAlgebra.lean#L874)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ∨ ∃ k, Q x k
```

### [dc_ag_linear](InterAlgebra.lean#L889)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a →
        H y b →
          H z c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c
```

### [dc_ag_distrib](InterAlgebra.lean#L912)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ad_aligned](InterAlgebra.lean#L928)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      (∀ {k x y u v : X},
          ¬Concise.NativeIncidencePlane.Origin Q k →
            N x u →
              N y v → Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v) →
        N o o → N x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [dc_ad_spread](InterAlgebra.lean#L947)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ad_rigid](InterAlgebra.lean#L963)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M N P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ad_agree](InterAlgebra.lean#L984)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ad_axis](InterAlgebra.lean#L1008)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [dc_ad_compare](InterAlgebra.lean#L1014)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y v →
          Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v
```

### [dc_ad_right](InterAlgebra.lean#L1026)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rt_incoming](InterAlgebra.lean#L1052)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o →
      M k o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k ∧
          Q k e ∧
            ∀ (a : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                Q a e → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q k a
```

### [dc_rt_contact](InterAlgebra.lean#L1059)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rt_return](InterAlgebra.lean#L1089)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_rt_free](InterAlgebra.lean#L1099)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e k →
        A x y →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e k
```

### [dc_rt_loop](InterAlgebra.lean#L1115)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e k →
        Q k e →
          A x y →
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ Q e e)
```

### [dc_rt_cycle](InterAlgebra.lean#L1124)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_an_group](InterAlgebra.lean#L1142)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws
      Q o
```

### [dc_an_swap](InterAlgebra.lean#L1145)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y x z
```

### [dc_an_unique](InterAlgebra.lean#L1151)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x z o →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [dc_an_axis](InterAlgebra.lean#L1155)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e n ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q n o
```

### [dc_an_left](InterAlgebra.lean#L1165)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o n x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o)
```

### [dc_an_right](InterAlgebra.lean#L1174)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x n y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o)
```

### [dc_an_order_two](InterAlgebra.lean#L1183)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a a e →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e a ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o
```

### [dc_an_contact](InterAlgebra.lean#L1195)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o → Q e e ∨ Q n e
```

### [dc_an_bridge](InterAlgebra.lean#L1204)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M G P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q G →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
        G x a → G y b → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o
```

### [dc_an_sum_axis](InterAlgebra.lean#L1210)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e j →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [dc_ar_sym](InterAlgebra.lean#L1219)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    (Q x y ↔ Q y x)
```

### [dc_ar_roll](InterAlgebra.lean#L1222)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a y →
        Q x e → Q y e
```

### [dc_ar_rotate](InterAlgebra.lean#L1242)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a b x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b a y →
        (Q x e ↔ Q y e)
```

### [dc_ar_right](InterAlgebra.lean#L1246)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x a u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o y b v →
          (Q u y ↔ Q x v)
```

### [dc_raw](InterCore.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
```

### [dc_at](InterCore.lean#L43)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [dc_closed](InterCore.lean#L47)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [dc_marked](InterCore.lean#L53)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
```

### [dc_live](InterCore.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P
```

### [dc_reflection](InterCore.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_at
      Q e →
    ∀ (H J : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J
```

### [dc_outside](InterCore.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [dc_excluded](InterCore.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e a → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o
```

### [dc_step](InterCore.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [dc_raw_axis](InterCore.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [dc_origin](InterCore.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q o
```

### [dc_faithful](InterCore.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_cyclic](InterCore.lean#L109)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.phl_read
      Q e P
```

### [dc_raw_exact](InterCore.lean#L127)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J
```

### [dc_raw_phase](InterCore.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    ∃ T,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T
```

### [dc_cross](InterCore.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A x a → B b a → P b u → B c x → P c d → A d v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [dc_outer](InterCore.lean#L148)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_middle](InterCore.lean#L162)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_square](InterCore.lean#L179)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_raw_root](InterCore.lean#L192)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_central](InterCore.lean#L202)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → P a u → P x b → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [dc_normal](InterCore.lean#L213)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H x a → J u a → J b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [dc_incoming](InterCore.lean#L225)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    ∃ H J i k,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J ∧
        H e i ∧ H i k ∧ Q k e
```

### [dc_other](InterCore.lean#L235)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x u v : X} {D M H J P T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q P T →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J →
        H x a → T u a → T b x → H b v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [dc_paths](InterCore.lean#L247)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [dc_period](InterCore.lean#L273)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i k : X} {D M A B H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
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

### [il_thin](InterCounter.lean#L40)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [ILPoint](InterCounter.lean#L45)

```lean
Type
```

### [il_loops](InterCounter.lean#L48)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
    Prop
```

### [il_cycle](InterCounter.lean#L55)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint
```

### [il_swap](InterCounter.lean#L61)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint
```

### [il_graph](InterCounter.lean#L67)

```lean
(Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint) →
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint →
      Prop
```

### [il_loop_eq](InterCounter.lean#L69)

```lean
∀
  {x y :
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
      x y →
    x = y
```

### [il_label](InterCounter.lean#L72)

```lean
∀
  {x y :
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint},
  Concise.NativeIncidenceDiagram.LocalBook.SameRow
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
      x y →
    x = y
```

### [il_radial](InterCounter.lean#L82)

```lean
∀
  (x y :
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint),
  Concise.NativeIncidencePlane.Radial
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
    x y
```

### [il_shift4](InterCounter.lean#L91)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_graph
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_swap)
```

### [il_split4](InterCounter.lean#L98)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint.first
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint.blank
  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_graph
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_swap)
```

### [il_pair4](InterCounter.lean#L106)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_graph
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_cycle)
  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_graph
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_cycle)
```

### [il_grid4](InterCounter.lean#L118)

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_grid
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_loops
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint.first
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ILPoint.blank
  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_graph
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_cycle)
```

### [il_counter](InterCounter.lean#L138)

```lean
∃ X Q e o f M P,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_thin
      Q e o f M P ∧
    ¬∃ a,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
          Q a
```

### [dc_ap_sep](InterFormula.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        Concise.NativeIncidencePlane.Same Q e a b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [dc_ap_unique](InterFormula.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [dc_ap_compat](InterFormula.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o u v b
```

### [dc_ap_zero](InterFormula.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o o x o
```

### [dc_ap_null](InterFormula.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Origin Q y →
      ∀ (x : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y o
```

### [dc_ap_equal](InterFormula.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x y a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o z y a →
          Concise.NativeIncidencePlane.Same Q y x z
```

### [dc_ap_change](InterFormula.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidencePlane.Same Q y z x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o z y a
```

### [dc_ap_linear](InterFormula.lean#L89)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ap_divide](InterFormula.lean#L99)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
          ∃ t,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o t a b
```

### [dc_ap_add](InterFormula.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ap_swap](InterFormula.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
          Q e o a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o y x b
```

### [dc_ap_coordinates](InterFormula.lean#L149)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [dc_ap_formula](InterFormula.lean#L158)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

### [transverse](InterInput.lean#L9)

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [ixc_literal](InterLiteral.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.transverse Q ↔
    ∃ e,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
        Q e
```

### [ixc_drop](InterLiteral.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P
```

### [ixc_weaken](InterLiteral.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.unscaled Q → Concise.ContactInput.transverse Q
```

### [dc_grid](InterLive.lean#L41)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [dc_axes](InterLive.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_grid
      Q e o P →
    ∀ {a : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o a ∨
          ∃ H J,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                Q H J ∧
              H e a
```

### [dc_touch](InterLive.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_grid
      Q e o P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
        Q x t → Q y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [il_raw](InterLive.lean#L63)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [il_at](InterLive.lean#L67)

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [il_outside](InterLive.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [il_reflection](InterLive.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
      Q e →
    ∀ (H J : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H J
```

### [il_moving](InterLive.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
        Q e
```

### [il_excluded](InterLive.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q A B →
      A e a → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o
```

### [il_raw_exact](InterLive.lean#L123)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J
```

### [il_step](InterLive.lean#L126)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_step
      Q e o M
```

### [il_raw_axis](InterLive.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [il_raw_part](InterLive.lean#L136)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    M x u →
      Q x e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∨
          ∃ t a V,
            Concise.NativeIncidencePlane.Radial Q f t ∧
              Q u t ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                  V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [il_raw_local](InterLive.lean#L141)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ∀ (x : X),
      Q x e →
        ∃ a V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [il_pin](InterLive.lean#L150)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    M x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q f u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [il_joint](InterLive.lean#L155)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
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

### [il_miss](InterLive.lean#L165)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ¬∃ k, Q e k ∧ Q o k
```

### [il_fixed](InterLive.lean#L174)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rb_still
      Q o
```

### [il_alone](InterLive.lean#L181)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Q o x → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o
```

### [il_origin](InterLive.lean#L197)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidencePlane.Origin Q o
```

### [ixc_failure](InterModels.lean#L45)

```lean
∃ X Q e o f M P,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_thin
      Q e o f M P ∧
    ¬Concise.ContactInput.transverse Q ∧
      ¬∃ a K L,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
            Q a K L
```

### [ixc_examples](InterModels.lean#L54)

```lean
∃ X Y Q R e i K L U V,
  Concise.ContactInput.transverse Q ∧
    Concise.ContactInput.transverse R ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
            R i U V ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_twice
                Q e K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_twice
                R i U ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                  K
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                    L
                    (Concise.ContactInput.transverse Q ∧
                      Concise.ContactInput.rows Q ∧
                        (Concise.ContactInput.transverse Q ↔ Concise.ContactInput.rows Q))) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                  U
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                    V
                    (Concise.ContactInput.transverse R ∧
                      Concise.ContactInput.rows R ∧
                        (Concise.ContactInput.transverse R ↔ Concise.ContactInput.rows R)))
```

### [dc_grid_at](InterNormalize.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i k : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        H i k →
          Q k e →
            ∃ U,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_closed
                Q i o U
```

### [dc_shift_step](InterNormalize.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f i j : X} {M A H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
            Q A →
          A f j →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
                Q e f M →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
                Q i j
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_shift
                  H J M)
```

### [dc_move_shift](InterNormalize.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {D M A H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      H e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
            Q A →
          A f j →
            ∃ N,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmx_map
                  Q N ∧
                N o i ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_step
                    Q i j N
```

### [dc_normalize](InterNormalize.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
      Q e o f M D P →
    ∃ i j N U,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
        Q i o j N D U
```

### [ixc_path](InterPhase.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i : X} {D M A B P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q A B →
        A e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.op_path
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i)
            A B e a
```

### [ixc_skew](InterPhase.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i j x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i y v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o u y a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o x v b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o
```

### [ixc_unitary](InterPhase.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
        Q e o i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o j i e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o i x u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o i y v →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o x y a ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o u v a)
```

### [ixc_values](InterPhase.lean#L91)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x y z u v : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      (∀ (a : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o x y a ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o u v a) →
        (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)
```

### [ixc_operators](InterPhase.lean#L108)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.transverse Q →
    ∃ e o f M D i n,
      have P :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i;
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o ∧
          P i n ∧
            D e f ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                  Q P P ∧
                (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∧
                  (∀ (x y z : X),
                      P x y → P y z → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x z o) ∧
                    (∀ (A B : X → X → Prop),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                            Q A B →
                          ∀ (x y z t : X), D x y → A x z → A y t → D z t) ∧
                      (∀ (x y u v : X),
                          D x u →
                            D y v →
                              ∀ (a : X),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                    Q e o x y a ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                    Q e o u v a) ∧
                        (∀ (x y u v : X),
                            P x u →
                              P y v →
                                ∀ (a : X),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                      Q e o x y a ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                      Q e o u v a) ∧
                          (∀ (x y u v a : X),
                              D x u →
                                D y v →
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                      Q e o u y a ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                      Q e o x v a)) ∧
                            ∀ (x y u v a b : X),
                              P x u →
                                P y v →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                      Q e o u y a →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                        Q e o x v b →
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o
```

### [ixc_return](InterReturn.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.transverse Q →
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
                          (Concise.ContactInput.transverse Q ∧
                            Concise.ContactInput.rows Q ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q R ∧
                                Concise.ContactInput.transverse R ∧
                                  (∀ (x : X),
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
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
                                    (∃ f M D,
                                        have P :=
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                            Q e o i;
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                                            Q e o f M D P ∧
                                          D e f ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                                                Q P P ∧
                                              (∀ (x y z : X),
                                                  P x y →
                                                    P y z →
                                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                                        Q x z o) ∧
                                                (∀ (x y u v a b : X),
                                                    P x u →
                                                      P y v →
                                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                                            Q e o u y a →
                                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                                              Q e o x v b →
                                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                                              Q a b o) ∧
                                                  (∀ (x y u v a : X),
                                                      P x u →
                                                        P y v → (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
                                                    (∀ (x y z : X),
                                                        D x y →
                                                          D y z →
                                                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q
                                                              x z) ∧
                                                      (∀ (A B : X → X → Prop),
                                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                                                              Q A B →
                                                            ∀ (x y z t : X), D x y → A x z → A y t → D z t) ∧
                                                        ∀ (x y u v a : X),
                                                          D x u →
                                                            D y v →
                                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                                                    Q e o u y a ↔
                                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                                                                    Q e o x v a) ∧
                                                                (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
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

### [ixc_record](InterReturn.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    Concise.ContactInput.transverse Q ∧ Z
```

### [ixc_frame](InterSelect.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.transverse Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
        Q e o f M D P
```

### [ixc_select](InterSelect.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.transverse Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        D e f ∧
          (∀ (x y : X), D x y → D y x) ∧
            (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∧
              (∀ (A B : X → X → Prop),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                      Q A B →
                    ∀ (x y z t : X), D x y → A x z → A y t → D z t) ∧
                ∀ (x y z t : X),
                  D x y →
                    D z t →
                      ∃ a,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o x z a ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o y t a
```

### [ixc_rows](InterSelect.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.transverse Q → Concise.ContactInput.rows Q
```

### [ixc_iff](InterSelect.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.transverse Q ↔ Concise.ContactInput.rows Q
```

### [ixc_previous](InterSelect.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.transverse Q ↔ Concise.ContactInput.unscaled Q
```

### [ixc_swap](InterSwap.lean#L41)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [ixc_rev](InterSwap.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
      Q e o f x y →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
      Q e o f y x
```

### [ixc_total](InterSwap.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (x : X),
      ∃ y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f x y
```

### [ixc_compare](InterSwap.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f z r →
        ∃ k,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o x z k ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y r k
```

### [ixc_bridge](InterSwap.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f)
```

### [ixc_twice](InterSwap.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f y z →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
```

### [ixc_axis](InterSwap.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f a x
```

### [ixc_commute](InterSwap.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z t : X} {D M H J P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f x y →
        H x z →
          H y t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
              Q e o f z t
```

### [ixc_restore](InterSwap.lean#L106)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f)
      P
```

### [ixc_free](InterTables.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
        Q x ↔
      ∃ y, Q x y)
```

### [ixc_pointed](InterTables.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_at
      Q x ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.un_at
      Q x
```

### [ixc_solution](InterTables.lean#L59)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {x : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q x K L ↔
    Concise.ContactInput.transverse Q ∧
      (Q x x ∨ ∃ n u, (∀ (t : X), ¬Q u t) ∧ Concise.ContactInput.shiftBy Q x n u ∧ Q n x) ∧
        Concise.ContactInput.readings Q x K L
```

### [ixc_preserve](InterTables.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o u v a)
```

### [ixc_adjoint](InterTables.lean#L74)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
        Q e o f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o u y a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x v a)
```

### [ixc_invariant](InterTables.lean#L81)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x y z u v : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
          Q e o f x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ixc_swap
            Q e o f y v →
          (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)
```

### [il_active](InterTurn.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
      ¬Concise.NativeIncidencePlane.Origin Q a →
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            H e a
```

### [il_contact](InterTurn.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ∀ (x : X),
      Q x e →
        ∃ a V,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
            V x a ∧
              ∃ H J,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                    Q H J ∧
                  H e a
```

### [il_reverse](InterTurn.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q y e
```

### [il_predecessor](InterTurn.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    M x f →
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q f x
```

### [il_rotate](InterTurn.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ∃ b D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
        D f b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
```

### [il_turn](InterTurn.lean#L99)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.il_raw
      Q e o f M P →
    ∃ j D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_raw
        Q e o j M D P
```

### [dc_av_aligned](InterVertical.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x
```

### [dc_av_unique](InterVertical.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f y →
        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b)
```

### [dc_av_anchor](InterVertical.lean#L70)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∃ k z,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o k f z ∧
        Q k e ∧ Q z f
```

### [dc_av_unit](InterVertical.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      (Q x f ↔ Q a e)
```

### [dc_av_contact](InterVertical.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a f x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f y →
        (Q x y ↔ Q a b)
```

### [dc_av_cover](InterVertical.lean#L108)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q f x →
      ∃ b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x
```

### [dc_av_read](InterVertical.lean#L116)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidencePlane.Same Q e z a ∧ Concise.NativeIncidencePlane.Same Q f z x
```

### [dc_av_test](InterVertical.lean#L130)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidencePlane.Same Q k x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k t → (Q x t ↔ Q y t)
```

### [dc_av_project](InterVertical.lean#L135)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e t → (Q z t ↔ Q a t)
```

### [dc_av_second](InterVertical.lean#L140)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b f x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o t f y →
            (Q z y ↔ Q b t)
```

### [dc_av_coordinates](InterVertical.lean#L147)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    ∀ (z : X),
      ∃ a b x,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o b f x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x z
```

### [dc_av_separate](InterVertical.lean#L158)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates Q e f
```

### [dc_av_same](InterVertical.lean#L168)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.dc_marked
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

