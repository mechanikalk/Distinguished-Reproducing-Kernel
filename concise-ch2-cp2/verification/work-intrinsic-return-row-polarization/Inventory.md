# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| input | 22 | 0 |
| names | 14 | 0 |
| pairs | 500 | 381 |
| totals | 703 | 543 |
| choice | 500 | 382 |
| scale | 718 | 560 |
| comparison | 518 | 389 |
| calculation | 746 | 579 |
| return | 827 | 630 |
| models | 10,403 | 8,030 |
| pure | 884 | 674 |
| alllocal | 10,418 | 8,043 |
| direct | 884 | 674 |
| cumulative | 13,767 | 10,829 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [pz_real](PolarComparison.lean#L46)

```lean
{X Y : Type} →
  (X → X → Prop) → X → X → Y → Y → (Y → Y → Y) → (Y → Y → Y) → (Y → Y → Y) → (X → Y → Prop) → Prop
```

### [pz_extend](PolarComparison.lean#L57)

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (X → Y → Prop) → X → Y × Y → Prop
```

### [pz_match](PolarComparison.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i z : X} {D M P : X → X → Prop} {Y : Type} {F : X → Y → Prop}
  {E O : Y} {n : X} {plus minus times : Y → Y → Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_real
            Q e o O E plus minus times F →
          ∀ {A B : Y} {Z : Y × Y},
            F a A →
              F b B →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_extend
                    Q e o i F z Z →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                      Q e o i a b z ↔
                    (A, B) = Z)
```

### [pz_compare](PolarComparison.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M P : X → X → Prop} {Y : Type} {F : X → Y → Prop} {E O : Y}
  {n : X} {plus minus times : Y → Y → Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_real
            Q e o O E plus minus times F →
          have G :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_extend
              Q e o i F;
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tn_compare
              Q e o (E, O) (fun a b => (plus a.fst b.fst, plus a.snd b.snd))
              (fun a b =>
                (minus (times a.fst b.fst) (times a.snd b.snd), plus (times a.fst b.snd) (times a.snd b.fst)))
              G ∧
            G i (O, E) ∧
              (∀ (a : X) (A : Y), F a A → G a (A, O)) ∧
                (∀ (a : X) (A : Y × Y), G a A → Concise.ContactInput.complexRow Q e a) ∧
                  ∀ (x y : X) (A B : Y × Y),
                    G x A →
                      G y B →
                        (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ A = B) ∧
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                              Q e o x y ↔
                            (A.fst, minus O A.snd) = B)
```

### [pz_terms](PolarExpansion.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
        Q e o x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y z →
          ∃ r u h p j,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x r ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y u ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z h ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q r u p ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u h j ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q p j a
```

### [pz_polar](PolarExpansion.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y v t : X} {D M P : X → X → Prop} {s n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x n o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
            Q e o x a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
              Q e o n b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o x x y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d e t →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q t t s →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o s y v →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d v c →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c
```

### [oppositeTotal](PolarInput.lean#L8)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → X → Prop
```

### [singleReturn](PolarInput.lean#L13)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → Prop
```

### [stableColumn](PolarInput.lean#L18)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → Prop
```

### [pz_encode](PolarPairs.lean#L43)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      Concise.ContactInput.realRow Q e a →
        Concise.ContactInput.realRow Q e b →
          ∃ x,
            Concise.ContactInput.complexRow Q e x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                Q e o i a b x
```

### [pz_decode](PolarPairs.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.ContactInput.complexRow Q e x →
          ∃ a b,
            Concise.ContactInput.realRow Q e a ∧
              Concise.ContactInput.realRow Q e b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                  Q e o i a b x
```

### [pz_pair_eq](PolarPairs.lean#L56)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.ContactInput.realRow Q e a →
          Concise.ContactInput.realRow Q e b →
            Concise.ContactInput.realRow Q e c →
              Concise.ContactInput.realRow Q e d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                    Q e o i a b x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                      Q e o i c d y →
                    (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c ∧
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b d)
```

### [pz_read](PolarPairs.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i z : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.ContactInput.realRow Q e a →
          Concise.ContactInput.realRow Q e b →
            Concise.ContactInput.realRow Q e c →
              Concise.ContactInput.realRow Q e d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                    Q e o i c d z →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                      Q e o i a b z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c ∧
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b d)
```

### [pz_reflect](PolarPairs.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b d i x y : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.ContactInput.realRow Q e a →
          Concise.ContactInput.realRow Q e b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                Q e o i a b x →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d o →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
                    Q e o x y ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                    Q e o i a d y)
```

### [pz_quadratic](PolarPhase.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e n →
        ∃ x a,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b a ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o x a n
```

### [pz_phase](PolarPhase.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ x y,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o x x y ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o x y e ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e
```

### [pz_coord](PolarProduct.lean#L41)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [pz_add](PolarProduct.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i x y z u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
          Q e o i a b x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
            Q e o i c d y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a c u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d v →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                  Q e o i u v z)
```

### [pz_product](PolarProduct.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i x y z u v : X} {D M P : X → X → Prop} {p q r s n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                    Q e o i a b x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                      Q e o i c d y →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o a c p →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                          Q e o b d q →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o a d r →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o b c s →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u q p →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q r s v →
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                                    Q e o x y z ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_coord
                                    Q e o i u v z)
```

### [pz_section](PolarReturn.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬∃ H,
        (∀ (r : X), H e r → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q r e) ∧
          (∀ (a b c u v z : X),
              H a u →
                H b v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o a b c →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o u v z →
                      H c z) ∧
            ∀ (a : X),
              Concise.ContactInput.complexRow Q e a →
                ∃ r s,
                  H a r ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o r r s ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o r s a
```

### [pz_description](PolarReturn.lean#L57)

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [pz_build](PolarReturn.lean#L70)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o i : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.ContactInput.readings Q e K L →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
            Q e o i K L
```

### [pz_return](PolarReturn.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    have N :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tl_missing
        (Concise.ContactInput.translateAll Q);
    ∃ e o n i K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.ContactInput.readings Q e K L ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o i i n ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                  Q e o i K L ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                    N e o i K L ∧
                  ∀ (T : Prop),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                        K L
                        (Concise.ContactInput.rows Q ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                                Q e o i K L ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_description
                                  N e o i K L ∧
                                ∀ (Z W : Prop),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                      K L Z W →
                                    (W ↔ Z))
                        T →
                      T
```

### [pz_cube](PolarScaling.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [pz_at](PolarScaling.lean#L45)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
        (K x e a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_shift
            Q e o x a)
```

### [pz_column](PolarScaling.lean#L55)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      ((∃ x, K x e a) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
          Q e o a)
```

### [pz_cube_axis](PolarScaling.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [pz_cube_one](PolarScaling.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
    Q e o e
```

### [pz_cube_zero](PolarScaling.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
    Q e o o
```

### [pz_cube_mul](PolarScaling.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
          Q e o b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
            Q e o c
```

### [pz_cube_recip](PolarScaling.lean#L88)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
          Q e o a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
          Q e o b
```

### [pz_partner_column](PolarScaling.lean#L95)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      ((∃ x, L x e a) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
          Q e o a)
```

### [pz_scale](PolarScaling.lean#L114)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → X → Prop
```

### [pz_scale_test](PolarScaling.lean#L117)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ (b : X),
        (∃ x, K x e b) ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
            Q e o b) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
            Q e o K a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
            Q e o a)
```

### [pz_scale_iff](PolarScaling.lean#L125)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
            Q e o K a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
            Q e o a)
```

### [pz_partner_scale_iff](PolarScaling.lean#L130)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
            Q e o L a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
            Q e o a)
```

### [pz_scale_inverse](PolarScaling.lean#L137)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
              Q e o K a ↔
            ∃ i,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o a i e ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o i a e ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                      Q e o K i ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                        Q e o L i ∧
                      ∀ (b c : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                            Q e o a b c →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                              Q e o i c b ∧
                            ((∃ x, K x e b) ↔ ∃ y, K y e c) ∧ ((∃ x, L x e b) ↔ ∃ y, L y e c))
```

### [pz_solve](PolarSolve.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c →
      ∃ d t s v y x n,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e d ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d e t ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q t t s ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q d v c ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                    Q e o s y v ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o x x y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e n ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x n o
```

### [pz_cycle](PolarSolve.lean#L60)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {H : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
      Q e o x x y →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o x y e →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x e →
        (∀ (r : X), H e r → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q r e) →
          (∀ (a b c u v z : X),
              H a u →
                H b v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o a b c →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o u v z →
                      H c z) →
            (∃ r s,
                H x r ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o r r s ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o r s x) →
              False
```

### [pz_two](PolarTotals.lean#L46)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o c : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c →
        ∃ x n a b z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x n o ∧
              K x e a ∧
                K n e b ∧
                  L x e z ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
                        Q e o z b ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c
```

### [pz_totals](PolarTotals.lean#L63)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o c : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      (Concise.ContactInput.oppositeTotal Q e K c ↔ Concise.ContactInput.complexRow Q e c)
```

### [pz_single](PolarTotals.lean#L74)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      (Concise.ContactInput.singleReturn Q e K ↔
        ∀ (a : X),
          Concise.ContactInput.complexRow Q e a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_cube
              Q e o a)
```

### [pz_stable](PolarTotals.lean#L81)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.readings Q e K L →
      (Concise.ContactInput.stableColumn Q e K ↔ Concise.ContactInput.singleReturn Q e K)
```

### [pz_from_rows](PolarTotals.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e K L,
      Concise.ContactInput.readings Q e K L ∧
        (∀ (c : X), Concise.ContactInput.oppositeTotal Q e K c ↔ Concise.ContactInput.complexRow Q e c) ∧
          (Concise.ContactInput.stableColumn Q e K ↔ Concise.ContactInput.singleReturn Q e K) ∧
            ∀ (c : X), (∃ x, K x e c) ↔ ∃ x, L x e c
```

### [pz_unique](PolarUnique.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X} {D M P : X → X → Prop} {Y : Type} {F : X → Y → Prop} {E O : Y}
  {n : X} {plus minus times : Y → Y → Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o i i n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_real
            Q e o O E plus minus times F →
          ∀ {G : X → Y × Y → Prop},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tn_compare
                Q e o (E, O) (fun a b => (plus a.fst b.fst, plus a.snd b.snd))
                (fun a b =>
                  (minus (times a.fst b.fst) (times a.snd b.snd),
                    plus (times a.fst b.snd) (times a.snd b.fst)))
                G →
              G i (O, E) →
                (∀ (a : X) (A : Y), F a A → G a (A, O)) →
                  Concise.ContactInput.complexRow Q e x →
                    ∀ (Z : Y × Y),
                      G x Z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_extend
                          Q e o i F x Z
```

### [pz_real_gap](PolarUnique.lean#L80)

```lean
∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y),
  ¬∀ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_common
          Q e o K L →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tn_components
            Q e o →
          ∃ F,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_real
              Q e o O E plus minus times F
```

### [pz_witness](PolarWitness.lean#L45)

```lean
∃ X Y Q R e o d E O D K L U V,
  have missing :=
    Concise.ContactInput.shiftBy Q e e d ∧
      Concise.ContactInput.oppositeTotal Q e K d ∧
        (¬∃ x, K x e d) ∧
          (¬∃ x, L x e d) ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                  Q e o K d ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                    Q e o L d ∧
                ¬Concise.ContactInput.singleReturn Q e K ∧ ¬Concise.ContactInput.stableColumn Q e K;
  have returned :=
    Concise.ContactInput.shiftBy R E E D ∧
      Concise.ContactInput.oppositeTotal R E U D ∧
        (∃ x, U x E D) ∧
          (∃ x, V x E D) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                R E O U D ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pz_scale
                R E O V D;
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_common
      Q e o K L ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tn_components
        Q e o ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ty_common
          R E O U V ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.tn_components
            R E O ∧
          (∀ (c : X), Concise.ContactInput.oppositeTotal Q e K c ↔ Concise.ContactInput.complexRow Q e c) ∧
            (∀ (c : Y), Concise.ContactInput.oppositeTotal R E U c ↔ Concise.ContactInput.complexRow R E c) ∧
              (missing ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                    K
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                      L missing)) ∧
                returned ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                    U
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
                      V returned)
```

