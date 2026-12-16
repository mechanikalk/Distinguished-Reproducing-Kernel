# Inventory of proof dependencies

Each row is the full transitive closure of the indicated roots. Counts overlap. See [proof-index.tsv](proof-index.tsv) for every statement and its scopes.

| Scope | Declarations | Theorems |
|---|---:|---:|
| literal | 12 | 0 |
| rule | 21 | 0 |
| observation | 12 | 0 |
| compatibility | 68 | 14 |
| solution | 48 | 0 |
| probe | 519 | 396 |
| motion | 486 | 370 |
| rigidity | 530 | 399 |
| depth | 533 | 406 |
| area | 524 | 403 |
| power | 726 | 568 |
| joint | 802 | 635 |
| return | 676 | 516 |
| model | 11,248 | 8,746 |
| pure | 849 | 670 |
| alllocal | 11,430 | 8,912 |
| direct | 849 | 670 |
| cumulative | 13,534 | 10,652 |

## Local declarations

These statements are printed from Lean. Types retain the quantifiers and premises in the checked terms.

### [raq_medial](RowAreaBase.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k l m : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c d j →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a c k →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d l →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j m →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q k l m
```

### [raq_neg_add](RowAreaBase.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d k l : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c d o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a c k →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d l →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q k l o
```

### [raq_cross](RowAreaBase.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x z u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b x v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a v z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b u z
```

### [raq_coords](RowAreaBase.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o x f b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o y e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y f b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [raq_span](RowAreaBase.lean#L73)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (test : X → Prop),
      test e →
        test f →
          (∀ {a x y : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o a x y →
                test x → test y) →
            (∀ {x y z : X},
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
                  test x → test y → test z) →
              ∀ (x : X), test x
```

### [raq_add_two](RowAreaBasis.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c k x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o k x a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o k y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o k u c
```

### [raq_scale_two](RowAreaBasis.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b y u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b a c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
            Q e f o x u c
```

### [raq_basis](RowAreaBasis.lean#L59)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y e u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y f v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a q →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o u v q
```

### [raq_tests](RowAreaBridge.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ev_test
        Q A ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
        Q e o A)
```

### [raq_link](RowAreaBridge.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_bridge
      Q e f o
```

### [raq_compact](RowAreaBridge.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_value
          Q R₀ e x y z ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o x y z)
```

### [raq_inverse](RowAreaBridge.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
          Q e o x y a →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_inverse
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
              Q R₀ x y)
            e z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
            Q e o a z)
```

### [raq_partner](RowAreaBridge.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
          Q R₀ e x y z ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
          Q e o x y z)
```

### [rax_samples](RowAreaChoice.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X} {D M P : X → X → Prop} {n : X}
  {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
        Q e R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_cycle
          Q R₀ e n →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_value
            Q R₀ e e e u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
              Q R₀ e n e v →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                  Q e o a e e u ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                  Q e o a) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                  Q e o b n e v ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                  Q e o b)
```

### [rax_degree](RowAreaChoice.lean#L51)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
        Q e
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
          Q e o a)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
          Q e o b) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
          Q e o a ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
          Q e o b)
```

### [rax_selection](RowAreaChoice.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P R₀ n u v b c,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
            Q e R₀ ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_cycle
              Q R₀ e n ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_value
                Q R₀ e e e u ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
                  Q R₀ e n e v ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                        Q e o c ∧
                      (∀ (i : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                              Q e o i ↔
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i c) ∧
                        (∀ (i : X),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                                Q e o i ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                                Q e o i) ∧
                          (∀ (i j : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                                  Q e
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                    Q e o i)
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                    Q e o j) ↔
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                                    Q e o i ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                                    Q e o j) ∧
                            ∀ (i j : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                                  Q e
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                    Q e o i)
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                    Q e o j) ↔
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                                    Q e o i e e u ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                                    Q e o j n e v
```

### [raq_move](RowAreaCycle.lean#L44)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → X → Prop) → Prop
```

### [raq_canonical](RowAreaCycle.lean#L47)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
      Q e o
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o)
```

### [raq_back](RowAreaCycle.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Q v k →
      Q u k →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
            Q e o x k v u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
              Q e o t k u z →
            (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z v ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o)
```

### [raq_cycle](RowAreaCycle.lean#L75)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_cycle
          Q R₀ x t ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o)
```

### [raq_recip](RowAreaDegree.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
        Q e o x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
        Q e o y x
```

### [raq_opposite](RowAreaDegree.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X} {D M P : X → X → Prop} {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
          Q e o a n e z →
        ∃ y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
              Q e o a e e y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_recip
              Q e o y z
```

### [raq_forward_count](RowAreaDegree.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_value
          Q R₀ e e e z →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
            Q e o a e e z ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
            Q e o a)
```

### [raq_reverse_count](RowAreaDegree.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X} {D M P : X → X → Prop} {n : X} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e n o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
            Q R₀ e n e z →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
              Q e o a n e z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
              Q e o a)
```

### [raq_effect](RowAreaEffect.lean#L40)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → X → Prop
```

### [raq_flip](RowAreaEffect.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j x y : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
        Q e f o x y q i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
        Q e f o x y q j i
```

### [raq_grow](RowAreaEffect.lean#L52)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c i j k x y : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o c i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
          Q e f o x y q i k →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
          Q e f o x y q j k
```

### [raq_join](RowAreaEffect.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j k l x y : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j l →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
          Q e f o x y q i k →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
            Q e f o x y q j k →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
            Q e f o x y q l k
```

### [raq_diagonal](RowAreaEffect.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
      Q e f o x y q i i
```

### [raq_factor](RowAreaEffect.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a q →
        ∀ (i j : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_effect
            Q e f o x y q i j
```

### [rax_contact](RowAreaJoint.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
        Q e R₀ ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
        Q e o R₀)
```

### [rax_identity](RowAreaJoint.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o fun x x_1 v u => Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v u) ∧
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
          Q e fun x x_1 v u => Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v u
```

### [rax_counter](RowAreaJoint.lean#L66)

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
        (∃ N,
            (Q e e ∧
                  N =
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                        Q e o e) ∨
                ¬Q e e ∧
                  N =
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o e)) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
                    N e o f M D P ∧
                  ∀ (x y z : X),
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                          Q e o e x y z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                          N e o e x y z) ∧
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                          Q e o e x y z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                          N e o e x y z)) ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
              Q e
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                Q e o e)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                Q e o e)
```

### [rax_joint](RowAreaJoint.lean#L82)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
            Q e K L ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
              Q e K L ∧
            (∀ (A : X → X → X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
                    Q e A ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
                    Q e o A) ∧
              (∀ (U V : X → X → X → Prop),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                      Q e U V ↔
                    (∀ (x y z : X),
                        U x y z ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                            Q e o x y z) ∧
                      ∀ (x y z : X),
                        V x y z ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                            Q e o x y z) ∧
                (∀ (i j : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                        Q e
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                          Q e o i)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                          Q e o j) ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                          Q e o i ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                          Q e o j) ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                      Q e
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o e)
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                        Q e o e)
```

### [raq_linear](RowAreaLinear.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y v u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a v t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a u z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
            Q e o x y t z
```

### [raq_add_map](RowAreaLinear.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k x y u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y v u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y k t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v k a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q u t b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
              Q e o x y a b
```

### [rax_literal](RowAreaLiteral.lean#L40)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.ContactInput.observe Q e K L ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
        Q e K L)
```

### [rax_model](RowAreaModels.lean#L42)

```lean
∃ X Q e K L,
  Concise.ContactInput.rows Q ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q e K L ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
          Q e K L ∧
        (∀ (x y : X),
            (∃ z, K x y z ∧ ∀ (t : X), K x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
              ∃ z, L x y z ∧ ∀ (t : X), L x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
          (∀ (b z : X) (N : X → X → Prop),
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sgl_frame
                  Q b z N) ∧
            ∀ (b : X) (U V : X → X → X → Prop),
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
                  Q b U V
```

### [rax_admits](RowAreaObserve.lean#L44)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → Prop
```

### [rax_observe](RowAreaObserve.lean#L49)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [rax_admission](RowAreaObserve.lean#L54)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
        Q e R₀ ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀)
```

### [rax_unique](RowAreaObserve.lean#L67)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ {R₁ : X → X → X → X → Prop},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
          Q e R₀ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
            Q e R₁ →
          R₀ x y v u → R₁ x y v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z
```

### [rax_formula](RowAreaObserve.lean#L72)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
        Q e K L ↔
      (∀ (x y z : X),
          K x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
              Q e o x y z) ∧
        ∀ (x y z : X),
          L x y z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
              Q e o x y z)
```

### [rax_exists](RowAreaObserve.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
        Q e K L
```

### [rax_agree](RowAreaObserve.lean#L91)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ {U₀ V₀ : X → X → X → Prop},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
          Q e K L →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
            Q e U₀ V₀ →
          (∀ (x y z : X), K x y z ↔ U₀ x y z) ∧ ∀ (x y z : X), L x y z ↔ V₀ x y z
```

### [raq_bridge](RowAreaRead.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [raq_separate](RowAreaRead.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ (k a : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
            Q e f o x k a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
            Q e f o y k a) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [raq_stationary](RowAreaRead.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x z : X} {D M A P : X → X → Prop} {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_bridge
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e q →
        (∀ (p : X), ∃ u, A p u) →
          (∀ {i j u v a b : X},
              A i u →
                A j v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
                      Q e f o i j a →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                        Q e o q a b →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
                        Q e f o u v b) →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
                Q A x z ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o q x z)
```

### [raq_first](RowAreaRead.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z v : X} {D M P : X → X → Prop} {q : X}
  {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_bridge
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₀ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a q →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
                Q (R₀ x y) v z ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o q v z)
```

### [raq_total](RowAreaRead.lean#L83)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_bridge
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₀ →
        ∀ (x y v : X),
          ∃ z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
              Q R₀ x y v z
```

### [raq_second](RowAreaRead.lean#L94)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c x y z v : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_bridge
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₀ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
            Q e o x y c →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
              Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
                Q R₀ x y)
              v z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
              Q e o c v z)
```

### [rax_raw](RowAreaResults.lean#L42)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e K L,
      Concise.ContactInput.observe Q e K L ∧
        ∀ (U V : X → X → X → Prop),
          Concise.ContactInput.observe Q e U V →
            (∀ (x y z : X), K x y z ↔ U x y z) ∧ ∀ (x y z : X), L x y z ↔ V x y z
```

### [rax_again](RowAreaResults.lean#L50)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M N P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.ContactInput.observe Q e K L →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
        Concise.ContactInput.observe N e K L ∧
          ∀ (U V : X → X → X → Prop),
            Concise.ContactInput.observe N e U V →
              (∀ (x y z : X), K x y z ↔ U x y z) ∧ ∀ (x y z : X), L x y z ↔ V x y z
```

### [rax_readings](RowAreaResults.lean#L64)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.ContactInput.observe Q e K L ∧
          (∀ (x y : X),
              (∃ z, K x y z ∧ ∀ (t : X), K x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                ∃ z, L x y z ∧ ∀ (t : X), L x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
            (∀ (U V : X → X → X → Prop),
                Concise.ContactInput.observe Q e U V ↔
                  (∀ (x y z : X),
                      U x y z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_compact
                          Q e o x y z) ∧
                    ∀ (x y z : X),
                      V x y z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ac_partner
                          Q e o x y z) ∧
              (∀ (i j : X),
                  Concise.ContactInput.observe Q e
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o i)
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                        Q e o j) ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                        Q e o i ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                        Q e o j) ∧
                (∃ N,
                    (N =
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K ∨
                        N =
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L) ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N ∧
                        Concise.ContactInput.observe N e K L ∧
                          ∀ (U V : X → X → X → Prop),
                            Concise.ContactInput.observe N e U V →
                              (∀ (x y z : X), K x y z ↔ U x y z) ∧ ∀ (x y z : X), L x y z ↔ V x y z) ∧
                  ¬Concise.ContactInput.observe Q e
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_eval
                        Q e o e)
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rgc_partner
                        Q e o e)
```

### [rax_fixed](RowAreaReturn.lean#L42)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [rax_solution](RowAreaReturn.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [rax_fixed_iff](RowAreaReturn.lean#L49)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_fixed
      Q e K L ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_fixed
      Q e K L
```

### [rax_solution_iff](RowAreaReturn.lean#L56)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.au_solution
      Q e K L
```

### [rax_recover](RowAreaReturn.lean#L65)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_fixed
      Q e K L
```

### [rax_input](RowAreaReturn.lean#L68)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q ↔
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q e K L
```

### [rax_cells](RowAreaReturn.lean#L78)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L →
    ∀ (x y : X),
      (∃ z, K x y z ∧ ∀ (t : X), K x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
        ∃ z, L x y z ∧ ∀ (t : X), L x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z
```

### [rax_same_mark](RowAreaReturn.lean#L88)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L U₀ V₀ : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
        Q e U₀ V₀ →
      (∀ (x y z : X), K x y z ↔ U₀ x y z) ∧ ∀ (x y z : X), L x y z ↔ V₀ x y z
```

### [rax_register](RowAreaReturn.lean#L96)

```lean
∀ (Z : Prop),
  Z →
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          G E U V →
        ∀ (T : Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
              U V Z T →
            T
```

### [rax_strength](RowAreaReturn.lean#L101)

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_record
            L Z)) ↔
    Concise.ContactInput.rows Q ∧ Z
```

### [rax_return](RowAreaReturn.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
          Q e K L ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
            Q e K L ∧
          (∀ (x y : X),
              (∃ z, K x y z ∧ ∀ (t : X), K x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
                ∃ z, L x y z ∧ ∀ (t : X), L x y t → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z) ∧
            (∀ (U V : X → X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
                    Q e U V →
                  (∀ (x y z : X), K x y z ↔ U x y z) ∧ ∀ (x y z : X), L x y z ↔ V x y z) ∧
              ∀ (T : Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                    K L
                    (Concise.ContactInput.rows Q ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
                          Q e K L ∧
                        (Concise.ContactInput.rows Q ↔
                            ∃ a U V,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
                                Q a U V) ∧
                          ∀ (Z W : Prop),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pure_chain
                                K L Z W →
                              (W ↔ Z))
                    T →
                  T
```

### [rax_relabel](RowAreaRigidity.lean#L45)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v : X} {D M P : X → X → Prop} {R₀ R₁ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₁ →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
              Q (R₀ x y) u z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
              Q (R₁ x y) v z
```

### [rax_action](RowAreaRigidity.lean#L58)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z v : X} {D M P : X → X → Prop} {R₀ R₁ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₁ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
            Q R₀ x y v z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
            Q R₁ x y v z
```

### [rax_read](RowAreaRigidity.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop} {R₀ R₁ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₁ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
              Q R₀ x y)
            a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_reproduce
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_action
              Q R₁ x y)
            a b
```

### [rax_dual](RowAreaRigidity.lean#L71)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {D M P : X → X → Prop} {R₀ R₁ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
          Q e o R₁ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
            Q R₀ e x y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_partner
            Q R₁ e x y z
```

### [rax_rigid](RowAreaRigidity.lean#L82)

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop}
  {L : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ {U₀ V₀ : X → X → X → Prop},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
          Q e K L →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
            Q e U₀ V₀ →
          (∀ (x y z : X), K x y z ↔ U₀ x y z) ∧ ∀ (x y z : X), L x y z ↔ V₀ x y z
```

### [rax_rigidity](RowAreaRigidity.lean#L95)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e K L,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
          Q e K L ∧
        (∀ (U V : X → X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_observe
                Q e U V →
              (∀ (x y z : X), K x y z ↔ U x y z) ∧ ∀ (x y z : X), L x y z ↔ V x y z) ∧
          (∀ (A B : X → X → X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
                  Q e A →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
                    Q e B →
                  ∀ (x y v u z : X),
                    A x y v u → B x y v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u z) ∧
            ∀ (A : X → X → X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_admits
                  Q e A →
                ∃ n z,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_cycle
                      Q A e n ∧
                    A n e e z ∧ Concise.NativeIncidencePlane.Origin Q z
```

### [rax_rule](RowAreaRule.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → X → Prop) → Prop
```

### [rax_cycle](RowAreaRule.lean#L50)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_cycle
          Q R₀ x t
```

### [rax_force](RowAreaRule.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_rule
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀
```

### [rax_rule_of_move](RowAreaRule.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_rule
        Q e o R₀
```

### [rax_iff](RowAreaRule.lean#L111)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {R₀ : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_rule
        Q e o R₀ ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.raq_move
        Q e o R₀)
```

### [rd_cut](RowDepth.lean#L41)

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → (X → Prop) → Prop
```

### [rd_depth](RowDepth.lean#L45)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop
```

### [rd_possible](RowDepth.lean#L51)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [rd_height](RowDepth.lean#L54)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [rd_terminal](RowDepth.lean#L58)

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [rd_seed](RowDepth.lean#L61)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X},
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_depth
      Q e o (fun x => True) a
```

### [rd_step](RowDepth.lean#L65)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {I₀ I₁ : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_depth
      Q e o I₀ x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
        Q I₀ I₁ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x e y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_depth
          Q e o I₁ y
```

### [rd_count](RowDepth.lean#L69)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
      Q e o a →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
      Q e o a
```

### [rd_common](RowDepth.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Q a u → ¬Q b u → Q a x → Q b x → Q a y → Q b y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [rd_no_four](RowDepth.lean#L90)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {I₀ I₁ I₂ I₃ I₄ : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
        Q I₀ I₁ →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
          Q I₁ I₂ →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
            Q I₂ I₃ →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
              Q I₃ I₄ →
            False
```

### [rd_three](RowDepth.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
        Q (fun x => True) (Q e) ∧
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
          Q (Q e) fun x => Q e x ∧ Q f x) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
          Q (fun x => Q e x ∧ Q f x) fun x => False
```

### [rd_move](RowDepth.lean#L127)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
          Q e o b
```

### [rd_bound](RowDepth.lean#L137)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
            Q e o a →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e ∨
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ∨
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c
```

### [rd_range](RowDepth.lean#L163)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
            Q e o a ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e ∨
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ∨
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c)
```

### [rd_max](RowDepth.lean#L178)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
            Q e o a →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c ∨
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ro_less
              Q e o a c
```

### [rd_height_iff](RowDepth.lean#L191)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
            Q e o a ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c)
```

### [rd_terminal_iff](RowDepth.lean#L209)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
            Q e o a ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c)
```

### [rd_equiv](RowDepth.lean#L229)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
        Q e o a ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
        Q e o a)
```

### [rd_transfer](RowDepth.lean#L235)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
        Q e o a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
        N e o a
```

### [rd_readback](RowDepth.lean#L245)

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q N →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
        Q e o a ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
        N e o a)
```

### [rd_from_rows](RowDepth.lean#L252)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P b c,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e e b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b e c ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rc_count
                Q e o c ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c o ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                    Q e o c ∧
                  (∀ (a : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_terminal
                          Q e o a ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                          Q e o a) ∧
                    (∀ (a : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_height
                            Q e o a ↔
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) ∧
                      (∀ (a : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_possible
                              Q e o a ↔
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a o ∨
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e ∨
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ∨
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) ∧
                        ∀ (I J K L S : X → Prop),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
                              Q I J →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
                                Q J K →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
                                  Q K L →
                                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rd_cut
                                    Q L S
```

### [rmv](RowMove.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [rmv_total](RowMove.lean#L41)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y v : X),
      ∃ u,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y v u
```

### [rmv_unique](RowMove.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y v u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y v t →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u t
```

### [rmv_change](RowMove.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y v u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x a →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y b →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v c →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u d →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                Q e o a b c d
```

### [rmv_adj](RowMove.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k x y u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o x y v u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o y x k t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o u k a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o v t b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [rmv_collapse](RowMove.lean#L77)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o a e e o
```

### [rmv_slide](RowMove.lean#L83)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → X → X → X → X → Prop
```

### [rmv_paired](RowMove.lean#L87)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → Prop
```

### [rmv_law](RowMove.lean#L93)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → Prop
```

### [rmv_realizes](RowMove.lean#L99)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
      Q e o
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o)
```

### [rmv_anchor](RowMove.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
          Q e o W x e e o →
        ∃ a, W e e a ∧ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a e
```

### [rmv_scale](RowMove.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i j y v : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
        Q e o W →
      W e e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o i j →
          W v y a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o v y b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o b j a
```

### [rmv_scalar](RowMove.lean#L134)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
        Q e o W →
      W e e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e i →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
              Q e o i i ∧
            ∀ {v y a b : X},
              W v y a →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                      Q e o v y b →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                      Q e o b i a
```

### [rmv_coefficient](RowMove.lean#L145)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y v : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
        Q e o W →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
            Q e o W x e e o →
          W v y a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o v y a
```

### [rmv_force](RowMove.lean#L154)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
        Q e o W →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
          Q e o W x y v u ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y v u)
```

### [rmv_iff](RowMove.lean#L167)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
        Q e o W ↔
      ∀ (x y v u : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
            Q e o W x y v u ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
            Q e o x y v u)
```

### [rmv_axis](RowMove.lean#L180)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a b →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
            Q e o x y x u ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b x u)
```

### [rmv_read](RowMove.lean#L193)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y u v : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
            Q e o x y v u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o v y c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o u y d →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o b c d
```

### [rmv_singular](RowMove.lean#L207)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      ((∃ v,
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v o ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
              Q e o x y v o) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o)
```

### [rmv_regular](RowMove.lean#L228)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o →
        ∀ (u : X),
          ∃ v,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                Q e o x y v u ∧
              ∀ (t : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                    Q e o x y t u →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t v
```

### [rmv_shared](RowMove.lean#L256)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y v : X} {D M P : X → X → Prop} {W : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (∀ (x y v : X),
        ∃ u,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
            Q e o W x y v u) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
          Q e o W →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o →
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v o →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
                  Q e o W x y v o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
                  Q e o W
```

### [rmv_from_rows](RowMove.lean#L285)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
            Q e o
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o) ∧
          (∀ (x y v : X),
              ∃ u,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                    Q e o x y v u ∧
                  ∀ (t : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                        Q e o x y v t →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t u) ∧
            (∀ (W : X → X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_law
                    Q e o W ↔
                  ∀ (x y v u : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
                        Q e o W x y v u ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                        Q e o x y v u) ∧
              (∀ (W : X → X → X → Prop),
                  (∀ (x y v : X),
                      ∃ u,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
                          Q e o W x y v u) →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
                        Q e o W →
                      (∃ x y a v,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                              Q e o x y a ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o ∧
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v o ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
                                  Q e o W x y v o) →
                        ∀ (x y v u : X),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
                              Q e o W x y v u ↔
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                              Q e o x y v u) ∧
                ∀ (x y a : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                      Q e o x y a →
                    ((∃ v,
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q v o ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                              Q e o x y v o) ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o) ∧
                      (¬Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o →
                        ∀ (u : X),
                          ∃ v,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                                Q e o x y v u ∧
                              ∀ (t : X),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                                    Q e o x y t u →
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t v)
```

### [observe](RowObservation.lean#L8)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop
```

### [rpb_test](RowProbe.lean#L44)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → Prop
```

### [rpb_coeff](RowProbe.lean#L52)

```lean
{X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → X → X → X → Prop
```

### [rpb_coeff_total](RowProbe.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      ∀ (v y : X),
        ∃ a,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
            Q e Z v y a
```

### [rpb_slide](RowProbe.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
          Q e Z v y a →
        Z x y v u →
          ∃ b,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a x b ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v b u
```

### [rpb_axis](RowProbe.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a y v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
          Q e Z v y a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [rpb_include](RowProbe.lean#L87)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Z x y v u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
          Q e o
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
            Q e Z)
          x y v u
```

### [rpb_edge](RowProbe.lean#L95)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y u v t : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
          Q e o
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
            Q e Z)
          x y v u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_slide
            Q e o
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
              Q e Z)
            y x k t →
          (Q u k ↔ Q v t)
```

### [rpb_level](RowProbe.lean#L107)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∃ s, Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e s ∧ Q s e
```

### [rpb_join](RowProbe.lean#L115)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {s : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e s →
      Q s e →
        ∀ (v u : X),
          ∃ k b d,
            ¬Concise.NativeIncidencePlane.Origin Q k ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o v k b ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                    Q e o u k b ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e d ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q d o ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b d s
```

### [rpb_fibre](RowProbe.lean#L143)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        ∃ x,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x k a
```

### [rpb_transfer](RowProbe.lean#L155)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j l y u v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o v y a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o u j a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
              Q e Z v y i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
                Q e Z u j l →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i o →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i l
```

### [rpb_same](RowProbe.lean#L197)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j l y u v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
          Q e o v y a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o u j a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
              Q e Z v y i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
                Q e Z u j l →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i l
```

### [rpb_scale](RowProbe.lean#L212)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i y v t : X} {D M P : X → X → Prop} {r : X}
  {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
          Q e Z e e r →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o r t →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
              Q e Z v y i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                Q e o v y a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                Q e o a t i
```

### [rpb_scalar](RowProbe.lean#L240)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      ∃ r,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_star
            Q e o r r ∧
          ∀ {v y i a : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
                Q e Z v y i →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o v y a →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
                  Q e o a r i
```

### [rpb_adj](RowProbe.lean#L251)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
        Q o Z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv_paired
        Q e o
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_coeff
          Q e Z)
```

### [rpb_law](RowProbe.lean#L270)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → X → X → Prop) → Prop
```

### [rpb_contact](RowProbe.lean#L274)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x y a →
      (Q e e ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.po_flip
              Q o x y ∨
          ¬Q e e ∧ Q x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e a o)
```

### [rpb_force](RowProbe.lean#L289)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
        Q e o Z →
      Z x y v u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
          Q e o x y v u
```

### [rpb_iff](RowProbe.lean#L303)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop} {Z : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
        Q e o Z ↔
      (∀ (x y v : X), ∃ u, Z x y v u) ∧
        ∀ {x y v u : X},
          Z x y v u →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
              Q e o x y v u)
```

### [rpb_realizes](RowProbe.lean#L328)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
      Q e o
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
        Q e o)
```

### [rpb_from_rows](RowProbe.lean#L332)

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.rows Q →
    ∃ e o f M D P,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
          Q e o f M D P ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
            Q e o
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
              Q e o) ∧
          (∀ (Z : X → X → X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_test
                  Q o Z →
                ∀ {x y v k u t a b : X},
                  Z x y v u →
                    Z y x k t →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                          Q e o u k a →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                            Q e o v t b →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b) ∧
            ∀ (Z : X → X → X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rpb_law
                  Q e o Z ↔
                (∀ (x y v : X), ∃ u, Z x y v u) ∧
                  ∀ {x y v u : X},
                    Z x y v u →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rmv
                        Q e o x y v u
```

### [rsh_singular](RowShear.lean#L39)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
              Q e o x y y ∨
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
              Q e o y x x →
          (A x y ↔ A a f)
```

### [rsh_both_flat](RowShear.lean#L53)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x f o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y f o →
            (A x y ↔ A a f)
```

### [rsh_lower](RowShear.lean#L66)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x f o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
              Q e o y f e →
            (A x y ↔ A a f)
```

### [rsh_unit_pivot](RowShear.lean#L79)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o y f e →
          (A x y ↔ A a f)
```

### [rsh_pivot](RowShear.lean#L85)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
            Q e o x f b →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o → (A x y ↔ A a f)
```

### [rsh_normal](RowShear.lean#L93)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
          Q e o A →
        (A x y ↔ A a f)
```

### [rsh_complete](RowShear.lean#L107)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o u v a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
            Q e o A →
          A x y → A u v
```

### [rsh_iff](RowShear.lean#L114)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y u v : X),
      (∀ (A : X → X → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
              Q e o A →
            A x y → A u v) ↔
        ∃ a,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o x y a ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o u v a
```

### [rsh_step](RowShearStep.lean#L38)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [rsh_test](RowShearStep.lean#L43)

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [rsh_invariant](RowShearStep.lean#L48)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (a : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
        Q e o fun x y =>
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o x y a
```

### [rsh_reverse](RowShearStep.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
        Q e o x y u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
        Q e o u y x
```

### [rsh_one](RowShearStep.lean#L72)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
        Q e o A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
          Q e o x y u →
        (A x y ↔ A u y)
```

### [rsh_two](RowShearStep.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y v : X} {D M A P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_test
        Q e o A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
          Q e o y x v →
        (A x y ↔ A x v)
```

### [rsh_alias](RowShearStep.lean#L81)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (y : X),
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
          Q e o x y u
```

### [rsh_from_zero](RowShearStep.lean#L86)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x o →
      ∀ (y : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
          Q e o x y y
```

### [rsh_set](RowShearStep.lean#L93)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b c k y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o y k b →
      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b o →
        ∀ (x : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c →
            ∃ u,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rsh_step
                  Q e o x y u ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
                  Q e o u k c
```

### [rsh_flat](RowShearStep.lean#L104)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
```

### [rsh_split](RowShearStep.lean#L113)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o y f e →
      ∃ c,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e c ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q f c y
```

### [rsp_offset](RowStep.lean#L40)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b k x u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidencePlane.Same Q k x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q k b
```

### [rsp_quiet](RowStep.lean#L49)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
        Q k y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o a y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q k b
```

### [rsp_displacement](RowStep.lean#L62)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ev_step
        Q x y u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b u →
        ∃ a,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y b
```

### [rsp_observe](RowStep.lean#L80)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
        Q e o a y b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ev_step
          Q x y u
```

### [rsp_iff](RowStep.lean#L96)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ev_step
        Q x y u ↔
      ∃ a b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o a y b ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x b u)
```

### [wa](RowWedge.lean#L39)

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
```

### [wa_total](RowWedge.lean#L44)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X),
      ∃ z,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o x y z
```

### [wa_unique](RowWedge.lean#L55)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o x y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [wa_aligned](RowWedge.lean#L63)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a
```

### [wa_compat](RowWedge.lean#L68)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y z →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o u v t
```

### [wa_first](RowWedge.lean#L76)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x f a
```

### [wa_second](RowWedge.lean#L84)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x f b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o e x b
```

### [wa_read](RowWedge.lean#L92)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x f a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x e a
```

### [wa_other](RowWedge.lean#L97)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b x : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o e x b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ap_value
        Q e o x f b
```

### [wa_unit](RowWedge.lean#L102)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
      Q e f o e f e
```

### [wa_self](RowWedge.lean#L105)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    ∀ (x : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x x o
```

### [wa_flip](RowWedge.lean#L112)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o y x b
```

### [wa_scale](RowWedge.lean#L119)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
          Q e o b x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
            Q e o b a c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
            Q e f o u y c
```

### [wa_collect](RowWedge.lean#L131)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j m z t : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a m i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q b t j →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q m t d →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q i j z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q c d z
```

### [wa_add](RowWedge.lean#L142)

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c k x y u : X} {D M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_marked
      Q e o f M D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
        Q e f o x k a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
          Q e f o y k b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y u →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.wa
              Q e f o u k c
```

