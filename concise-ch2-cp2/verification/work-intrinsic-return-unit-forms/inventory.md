# Local declarations

The 233 named theorems, 33 definitions and one abbreviation in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnUnitAffine

### [mg_affine](ReturnUnitAffine.lean#L36)

Def · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X → X → X → Prop
```

### [mg_affine_value](ReturnUnitAffine.lean#L39)

Theorem · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f)
      (x y : X),
      ∃ u,
        Concise.NativeIncidencePlane.Radial Q e u ∧
          mg_affine
            Q e f s x y u
```

### [mg_affine_unique](ReturnUnitAffine.lean#L45)

Theorem · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_affine
        Q e f s x y a →
      mg_affine
          Q e f s x y b →
        a = b
```

### [mg_lift](ReturnUnitAffine.lean#L52)

Theorem · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y u : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Grid Q e f a b x →
      Concise.NativeIncidencePlane.Grid Q e f c d y →
        (mg_form
            Q e f s (e, a, b) (e, c, d) u ↔
          mg_affine
            Q e f s x y u)
```

### [mg_first](ReturnUnitAffine.lean#L67)

Theorem · Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    s.val = e →
      (rf_value
          Q
          (State.Deflect
            Q e)
          e x y z ↔
        ∃ a b,
          mg_affine
              Q e f s x y a ∧
            Concise.NativeIncidencePlane.Times Q e f a a b ∧ Concise.NativeIncidencePlane.Times Q e f a b z)
```

### [mg_second](ReturnUnitAffine.lean#L78)

Theorem · Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      (rf_partner
          Q
          (State.Deflect
            Q e)
          e x y z ↔
        ∃ a b c,
          mg_affine
              Q e f s x y a ∧
            Concise.NativeIncidencePlane.Times Q e f a a b ∧
              Concise.NativeIncidencePlane.Times Q e f a b c ∧
                Concise.NativeIncidencePlane.Reciprocal Q e f c z)
```

### [mg_measure](ReturnUnitAffine.lean#L90)

Def · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X → X → X → X → Prop
```

### [mg_formula](ReturnUnitAffine.lean#L96)

Theorem · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y u v t : X}
  {s :
    mg_side
      Q e f}
  {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_affine
        Q e f s x x u →
      mg_affine
          Q e f s y y v →
        mg_affine
            Q e f s x y a →
          mg_affine
              Q e f s y x b →
            Concise.NativeIncidencePlane.Times Q e f u v d →
              Concise.NativeIncidencePlane.Times Q e f a b c →
                (mg_measure
                    Q e f s x y q t ↔
                  ¬Concise.NativeIncidencePlane.Origin Q d ∧
                    Concise.NativeIncidencePlane.Plus Q e f t q e ∧
                      Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [mg_metric](ReturnUnitAffine.lean#L112)

Theorem · Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y t : X}
  {s :
    mg_side
      Q e f}
  {q : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Grid Q e f a b x →
      Concise.NativeIncidencePlane.Grid Q e f c d y →
        (mg_measure
            Q e f s x y q t ↔
          mg_read
            Q e f o s (e, a, b) (e, c, d) q t)
```

## ReturnUnitBall

### [mg_compact](ReturnUnitBall.lean#L37)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    s.val = e →
      mg_affine
          Q e f s x x u →
        State.SquareValue
            Q e f u ∧
          ¬Concise.NativeIncidencePlane.Origin Q u
```

### [mg_boundary](ReturnUnitBall.lean#L46)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X}
  {s :
    mg_side
      Q e f}
  {n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
        mg_affine
            Q e f s x x u →
          (n = e ↔ Concise.NativeIncidencePlane.Origin Q u)
```

### [mg_inside](ReturnUnitBall.lean#L54)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X}
  {s :
    mg_side
      Q e f}
  {n : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
        mg_affine
            Q e f s x x u →
          (State.NormLess
              Q e n e ↔
            State.SquareValue
                Q e f u ∧
              ¬Concise.NativeIncidencePlane.Origin Q u)
```

### [mg_can_measure](ReturnUnitBall.lean#L71)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    mg_affine
        Q e f s x x u →
      ((∃ q t,
          mg_measure
            Q e f s x o q t) ↔
        ¬Concise.NativeIncidencePlane.Origin Q u)
```

### [mg_sphere](ReturnUnitBall.lean#L82)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X}
  {s :
    mg_side
      Q e f}
  {n : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
        (n = e ↔
          ¬∃ q t,
              mg_measure
                Q e f s x o q t)
```

### [mg_retained](ReturnUnitBall.lean#L93)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u t : X}
  {s :
    mg_side
      Q e f}
  {q : X},
  State.Start
      Q e f o →
    mg_affine
        Q e f s x x u →
      mg_measure
          Q e f s x o q t →
        (State.SquareValue
            Q e f t ↔
          State.SquareValue
            Q e f u)
```

### [mg_ball](ReturnUnitBall.lean#L102)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X}
  {s :
    mg_side
      Q e f}
  {n : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
        (State.NormLess
            Q e n e ↔
          ∃ q t,
            mg_measure
                Q e f s x o q t ∧
              State.SquareValue
                Q e f t)
```

## ReturnUnitCenter

### [mg_center_root](ReturnUnitCenter.lean#L55)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    mg_center
        Q M →
      M e a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a ∧
          Concise.NativeIncidencePlane.Times Q e f a a e ∧
            ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y
```

### [mg_center_unique](ReturnUnitCenter.lean#L67)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    mg_center
        Q M →
      ∃ r,
        M e r.val ∧
          (∀ {x y : X},
              M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y) ∧
            ∀
              (t :
                mg_side
                  Q e f),
              (∀ {x y : X},
                  M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e t.val x y) →
                t = r
```

### [mg_center_square](ReturnUnitCenter.lean#L74)

Theorem · Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    mg_center
        Q M →
      mg_central_involutive
          Q M ∧
        ev_pull
            Q M ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e)
            (State.SaturateRows
              Q M)
```

### [mg_center_row](ReturnUnitCenter.lean#L80)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    D x a →
      D y b →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [mg_center_refine](ReturnUnitCenter.lean#L86)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_center
          Q N →
        (∀ {x y : X}, M x y → ∃ z, N x z ∧ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y) →
          mg_center
            Q M
```

### [mg_center_id](ReturnUnitCenter.lean#L102)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} (Q : X → X → Prop),
  mg_center
    Q Eq
```

### [mg_center_neg](ReturnUnitCenter.lean#L106)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_center
      Q
      (po_neg
        Q o)
```

### [mg_center_classify](ReturnUnitCenter.lean#L112)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    mg_center_law
      Q o
```

## ReturnUnitCenterAcross

### [mg_center_push](ReturnUnitCenterAcross.lean#L45)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    mg_center
        Q M →
      mg_center
        R
        (State.Across
          G M)
```

### [mg_either_push](ReturnUnitCenterAcross.lean#L61)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {O : Y}
  {G : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G o O →
      mg_either
          Q o M →
        mg_either
          R O
          (State.Across
            G M)
```

### [mg_center_across](ReturnUnitCenterAcross.lean#L79)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {o : X} {Y : Type} {R : Y → Y → Prop} {O : Y} {G : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G o O →
      mg_center_law
          R O →
        mg_center_law
          Q o
```

## ReturnUnitCenterBase

### [mg_center](ReturnUnitCenterBase.lean#L51)

Def · Unmarked operation on binary incidence, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [mg_either](ReturnUnitCenterBase.lean#L57)

Def · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [mg_center_law](ReturnUnitCenterBase.lean#L61)

Def · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

## ReturnUnitCenterFlip

### [mg_center_flip_twice](ReturnUnitCenterFlip.lean#L35)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {N : X → X → Prop},
  cf_seed
      Q e o N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
      (po_flip
        (po_flip
          Q o)
        o)
      Q
```

### [mg_center_flip_bridge](ReturnUnitCenterFlip.lean#L47)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D N : X → X → Prop},
  cf_seed
      Q e o N →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (po_flip
          Q o)
        (po_flip
          Q o)
        D ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D)
```

### [mg_center_flip_maps](ReturnUnitCenterFlip.lean#L59)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N : X → X → Prop},
  cf_seed
      Q e o N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
        (po_neg
          Q o) →
      (mg_center
          (po_flip
            Q o)
          M ↔
        mg_center
          Q M)
```

### [mg_center_flip_either](ReturnUnitCenterFlip.lean#L84)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N : X → X → Prop},
  cf_seed
      Q e o N →
    (mg_either
        (po_flip
          Q o)
        o M ↔
      mg_either
        Q o M)
```

### [mg_center_flip](ReturnUnitCenterFlip.lean#L95)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    sgl_frame
        Q e o (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e) →
      mg_center_law
          Q o →
        mg_center_law
          (po_flip
            Q o)
          o
```

## ReturnUnitCentralNorm

### [mg_central_unit](ReturnUnitCentralNorm.lean#L40)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_contacts
            Q M →
          M e a →
            (∃ b,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b ∧
                  Concise.NativeIncidencePlane.Times Q e f a b e) ∧
              ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y
```

### [mg_central_right](ReturnUnitCentralNorm.lean#L76)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y →
      State.RightScale
        Q e f a x y
```

### [mg_central_norm_iff](ReturnUnitCentralNorm.lean#L86)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      (mg_central
            Q e M ∧
          mg_central_contacts
            Q M ↔
        ∃ a b,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b ∧
            Concise.NativeIncidencePlane.Times Q e f a b e ∧
              ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y)
```

### [mg_central_preserves](ReturnUnitCentralNorm.lean#L103)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_contacts
            Q M →
          ev_pull
              Q M ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e)
              (State.SaturateRows
                Q M)
```

## ReturnUnitCentralSpread

### [mg_central_origin](ReturnUnitCentralSpread.lean#L40)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    mg_central
        Q e M →
      M o y → y = o
```

### [mg_central_neighbor](ReturnUnitCentralSpread.lean#L55)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M N : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_contacts
            Q M →
          sc_pair
              Q D N →
            M x a →
              D x b →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                  Q x y → M y u → N y v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [mg_central_across](ReturnUnitCentralSpread.lean#L66)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u v : X} {D M N : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_contacts
            Q M →
          sc_pair
              Q D N →
            M x a →
              D x b →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                  M y u →
                    D y v →
                      ¬Concise.NativeIncidencePlane.Radial Q x y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [mg_central_match](ReturnUnitCentralSpread.lean#L86)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x u v : X} {D M N : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_contacts
            Q M →
          sc_pair
              Q D N →
            M e a →
              D e a →
                ¬Concise.NativeIncidencePlane.Origin Q x →
                  M x u → D x v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

## ReturnUnitCommutation

### [mg_central](ReturnUnitCommutation.lean#L40)

Def · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [mg_central_line](ReturnUnitCommutation.lean#L46)

Def · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [mg_central_involutive](ReturnUnitCommutation.lean#L49)

Def · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [mg_central_move](ReturnUnitCommutation.lean#L54)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x : X),
      ∃ D y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e) D ∧
          D x y ∧ Concise.NativeIncidencePlane.Radial Q e y
```

### [mg_central_axis](ReturnUnitCommutation.lean#L68)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_central
        Q e M →
      Concise.NativeIncidencePlane.Radial Q e x → M x y → Concise.NativeIncidencePlane.Radial Q e y
```

### [mg_central_scale](ReturnUnitCommutation.lean#L75)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_line
            Q e M →
          M e a → M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y
```

### [mg_central_line_of_pull](ReturnUnitCommutation.lean#L88)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ev_pull
        Q M →
      mg_central_line
        Q e M
```

### [mg_central_pull](ReturnUnitCommutation.lean#L94)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      Concise.NativeIncidencePlane.Radial Q e a →
        (∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y) →
          ev_pull
            Q M
```

### [mg_central_of_scale](ReturnUnitCommutation.lean#L109)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y) →
      mg_central
        Q e M
```

### [mg_central_homogeneous](ReturnUnitCommutation.lean#L122)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        (mg_central_line
            Q e M ↔
          ev_pull
            Q M)
```

### [mg_central_iff](ReturnUnitCommutation.lean#L132)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      (mg_central
            Q e M ∧
          mg_central_line
            Q e M ↔
        ∃ a,
          Concise.NativeIncidencePlane.Radial Q e a ∧
            ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y)
```

### [mg_central_graph](ReturnUnitCommutation.lean#L146)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_line
            Q e M →
          M e a →
            (∀ (b : X), M e b → b = a) ∧
              ∀ (x y : X),
                (∃ z, M x z ∧ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y) ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y
```

### [mg_central_one](ReturnUnitCommutation.lean#L162)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} (Q : X → X → Prop) (e x : X),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e e x x
```

### [mg_central_square](ReturnUnitCommutation.lean#L167)

Theorem · Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_line
            Q e M →
          M e a →
            (mg_central_involutive
                Q M ↔
              Concise.NativeIncidencePlane.Times Q e f a a e)
```

### [mg_central_classify](ReturnUnitCommutation.lean#L181)

Theorem · Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (ev_pull
          Q M ∧
        mg_central
            Q e M ∧
          mg_central_involutive
            Q M ↔
      (∀ (x : X), ∃ y, M x y) ∧
        ∃ a,
          Concise.NativeIncidencePlane.Times Q e f a a e ∧
            ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y)
```

### [mg_central_switch](ReturnUnitCommutation.lean#L198)

Def · Central contacts, isometry counterexample and conjugation

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [mg_central_switch_total](ReturnUnitCommutation.lean#L202)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (x : X),
      ∃ y,
        mg_central_switch
          Q e o x y
```

### [mg_central_switch_norm](ReturnUnitCommutation.lean#L210)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_central_switch
        Q e o x y →
      ∀ (a : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x a ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y a
```

### [mg_central_switch_reverse](ReturnUnitCommutation.lean#L217)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_central_switch
        Q e o x y →
      mg_central_switch
        Q e o y x
```

### [mg_central_switch_single](ReturnUnitCommutation.lean#L223)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_central_switch
        Q e o x y →
      mg_central_switch
          Q e o x z →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

### [mg_central_switch_commutes](ReturnUnitCommutation.lean#L231)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    mg_central
      Q e
      (mg_central_switch
        Q e o)
```

### [mg_central_switch_moves](ReturnUnitCommutation.lean#L253)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_central_switch
        Q e o e e ∧
      ∃ x y,
        Concise.NativeIncidencePlane.Grid Q e f e e x ∧
          mg_central_switch
              Q e o x y ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [mg_central_counterexample](ReturnUnitCommutation.lean#L276)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∃ M,
      (∀ (x : X), ∃ y, M x y) ∧
        (∀ (y : X), ∃ x, M x y) ∧
          (∀ {x y z : X}, M x y → M x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
            (∀ {x y : X},
                M x y →
                  ∀ (a : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x a ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y a) ∧
              mg_central
                  Q e M ∧
                mg_central_involutive
                    Q M ∧
                  ¬mg_central_line
                        Q e M ∧
                    ¬ev_pull
                        Q M
```

## ReturnUnitCone

### [mg_cone_slot](ReturnUnitCone.lean#L35)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_slot
        Q e f a a x →
      State.SquareValue
          Q e f x ∧
        (Concise.NativeIncidencePlane.Origin Q x ↔ Concise.NativeIncidencePlane.Origin Q a)
```

### [mg_cone_sum](ReturnUnitCone.lean#L47)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.SquareValue
        Q e f x →
      State.SquareValue
          Q e f y →
        Concise.NativeIncidencePlane.Plus Q e f x y z →
          (Concise.NativeIncidencePlane.Origin Q z ↔
            Concise.NativeIncidencePlane.Origin Q x ∧ Concise.NativeIncidencePlane.Origin Q y)
```

### [mg_cone_tail](ReturnUnitCone.lean#L62)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y z : X},
  State.Start
      Q e f o →
    hg_slot
        Q e f a a x →
      hg_slot
          Q e f b b y →
        Concise.NativeIncidencePlane.Plus Q e f x y z →
          State.SquareValue
              Q e f z ∧
            (Concise.NativeIncidencePlane.Origin Q z ↔
              Concise.NativeIncidencePlane.Origin Q a ∧ Concise.NativeIncidencePlane.Origin Q b)
```

### [mg_cone_triple](ReturnUnitCone.lean#L71)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (Concise.NativeIncidencePlane.Origin Q A.fst ∧
        Concise.NativeIncidencePlane.Origin Q A.snd.fst ∧ Concise.NativeIncidencePlane.Origin Q A.snd.snd ↔
      A = (o, o, o))
```

### [mg_cone_compact](ReturnUnitCone.lean#L81)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A : X × X × X},
  State.Start
      Q e f o →
    s.val = e →
      mg_form
          Q e f s A A u →
        State.SquareValue
            Q e f u ∧
          (u = o ↔ A = (o, o, o))
```

### [mg_cone_negative](ReturnUnitCone.lean#L95)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z w u : X}
  {s :
    mg_side
      Q e f}
  {A : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      mg_form
          Q e f s A A u →
        hg_slot
            Q e f A.fst A.fst x →
          hg_slot
              Q e f A.snd.fst A.snd.fst y →
            hg_slot
                Q e f A.snd.snd A.snd.snd z →
              Concise.NativeIncidencePlane.Plus Q e f y z w →
                Concise.NativeIncidencePlane.Plus Q e f w u x ∧
                  (u = o ↔ x = w) ∧
                    (State.SquareValue
                          Q e f u ∧
                        ¬Concise.NativeIncidencePlane.Origin Q u ↔
                      State.NormBelow
                          Q e f w x ∧
                        w ≠ x)
```

### [mg_cone_infinity](ReturnUnitCone.lean#L117)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A : X × X × X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      mg_form
          Q e f s A A u →
        State.SquareValue
            Q e f u →
          Concise.NativeIncidencePlane.Origin Q A.fst → A = (o, o, o) ∧ u = o
```

### [mg_cone_leading](ReturnUnitCone.lean#L128)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A : X × X × X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      mg_form
          Q e f s A A u →
        State.SquareValue
            Q e f u →
          ¬Concise.NativeIncidencePlane.Origin Q u → ¬Concise.NativeIncidencePlane.Origin Q A.fst
```

### [mg_cone_witness](ReturnUnitCone.lean#L135)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      hg_vector
          Q e (e, e, o) ∧
        (e, e, o) ≠ (o, o, o) ∧
          mg_form
              Q e f s (e, e, o) (e, e, o) o ∧
            ∀ (B : X × X × X) (q t : X),
              ¬mg_read
                  Q e f o s (e, e, o) B q t
```

### [mg_cone_rescale](ReturnUnitCone.lean#L154)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k u v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  State.Start
      Q e f o →
    mg_form
        Q e f s A A u →
      mg_form
          Q e f s B B v →
        hg_scale
            Q e f k A B →
          ¬Concise.NativeIncidencePlane.Origin Q k →
            (State.SquareValue
                  Q e f u ↔
                State.SquareValue
                  Q e f v) ∧
              (Concise.NativeIncidencePlane.Origin Q u ↔ Concise.NativeIncidencePlane.Origin Q v)
```

### [mg_cone_normalize](ReturnUnitCone.lean#L175)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      ¬Concise.NativeIncidencePlane.Origin Q A.fst →
        ∃ k a b,
          ¬Concise.NativeIncidencePlane.Origin Q k ∧
            hg_scale
                Q e f k A (e, a, b) ∧
              (∀ (l : X) (C : X × X × X),
                  hg_scale
                      Q e f l A C →
                    C.fst = e → l = k ∧ C = (e, a, b)) ∧
                ∃ x, Concise.NativeIncidencePlane.Grid Q e f a b x
```

### [mg_cone_affine](ReturnUnitCone.lean#L192)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A : X × X × X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      hg_vector
          Q e A →
        mg_form
            Q e f s A A u →
          (State.SquareValue
                Q e f u ∧
              ¬Concise.NativeIncidencePlane.Origin Q u ↔
            ∃ k a b x v,
              ¬Concise.NativeIncidencePlane.Origin Q k ∧
                hg_scale
                    Q e f k A (e, a, b) ∧
                  Concise.NativeIncidencePlane.Grid Q e f a b x ∧
                    mg_form
                        Q e f s (e, a, b) (e, a, b) v ∧
                      State.SquareValue
                          Q e f v ∧
                        ¬Concise.NativeIncidencePlane.Origin Q v ∧
                          ∀ (l : X) (C : X × X × X),
                            hg_scale
                                Q e f l A C →
                              C.fst = e → l = k ∧ C = (e, a, b))
```

### [mg_cone_domain](ReturnUnitCone.lean#L212)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  State.Start
      Q e f o →
    s.val = e →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          (A ≠ (o, o, o) ∧ B ≠ (o, o, o) ↔
            ∃ q t,
              mg_read
                Q e f o s A B q t)
```

### [mg_cone_exterior](ReturnUnitCone.lean#L232)

Theorem · Positive domain, boundary and exterior

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      hg_vector
          Q e (o, e, o) ∧
        mg_form
            Q e f s (o, e, o) (o, e, o) s.val ∧
          ¬Concise.NativeIncidencePlane.Origin Q s.val ∧
            ¬State.SquareValue
                  Q e f s.val ∧
              (∀ (k a b : X),
                  ¬hg_scale
                      Q e f k (o, e, o) (e, a, b)) ∧
                ∃ q t,
                  mg_read
                    Q e f o s (o, e, o) (o, e, o) q t
```

## ReturnUnitContact

### [mg_central_contacts](ReturnUnitContact.lean#L39)

Def · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [mg_central_onto](ReturnUnitContact.lean#L43)

Theorem · Supporting result

```lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x : X), ∃ y, M x y) →
    mg_central_involutive
        Q M →
      ∀ (x : X),
        ∃ y,
          State.SaturateRows
            Q M y x
```

### [mg_central_bridge](ReturnUnitContact.lean#L50)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central_involutive
          Q M →
        mg_central_contacts
            Q M →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
            (State.SaturateRows
              Q M)
```

### [mg_central_aligned](ReturnUnitContact.lean#L69)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        ¬Concise.NativeIncidencePlane.Origin Q x →
          M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
```

### [mg_central_parallel](ReturnUnitContact.lean#L83)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
            (State.SaturateRows
              Q M) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q
            (State.SaturateRows
              Q M)
```

### [mg_central_line_of_bridge](ReturnUnitContact.lean#L95)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
            (State.SaturateRows
              Q M) →
          mg_central_line
            Q e M
```

### [mg_central_contacts_pull](ReturnUnitContact.lean#L104)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      mg_central
          Q e M →
        mg_central_involutive
            Q M →
          mg_central_contacts
              Q M →
            ev_pull
              Q M
```

## ReturnUnitDual

### [mg_move_origin](ReturnUnitDual.lean#L50)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {O : Y},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
        (∀ (v : Y), Concise.NativeIncidencePlane.Origin R v → v = O) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (mg_other
              Q)
            (po_flip
              R O)
            T
```

### [mg_cells](ReturnUnitDual.lean#L60)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {C : Y → Y → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
    ir_carry
        T K C →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
          (State.Links
            C) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
          (State.Links
            K)
```

### [mg_dual](ReturnUnitDual.lean#L70)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    rf_solution
        (mg_other
          Q)
        e K L ∧
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (State.Links
              K) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (mg_other
              Q)
            (State.Links
              L) ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (State.Links
              L) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (mg_other
              Q)
            (State.Links
              K))
```

### [mg_same_solution](ReturnUnitDual.lean#L95)

Theorem · Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {D : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q →
      rf_solution
        D e K L
```

### [mg_exact](ReturnUnitDual.lean#L112)

Theorem · Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {D : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    (rf_solution
        D e K L ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q ∨
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D
          (mg_other
            Q))
```

### [mg_dual_return](ReturnUnitDual.lean#L125)

Theorem · Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum
        (mg_other
          Q) ∧
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (mg_other
              Q) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (mg_other
              (mg_other
                Q))
            Q ∧
          (∀ (D : X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                  (mg_other
                    Q)
                  (mg_other
                    Q)
                  D ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D) ∧
            (∀ (e : X) (K L : X → X → X → Prop),
                rf_solution
                    Q e K L ↔
                  rf_solution
                    (mg_other
                      Q)
                    e K L) ∧
              ∃ e K L,
                rf_solution
                    Q e K L ∧
                  (∀ (D : X → X → Prop),
                      rf_solution
                          D e K L ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D Q ∨
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent D
                            (mg_other
                              Q)) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                          (State.Links
                            K) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                          (mg_other
                            Q)
                          (State.Links
                            L) ∨
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
                          (State.Links
                            L) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                          (mg_other
                            Q)
                          (State.Links
                            K))
```

## ReturnUnitExterior

### [minor](ReturnUnitExterior.lean#L40)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X → Prop
```

### [row](ReturnUnitExterior.lean#L43)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X × X → Prop
```

### [scale](ReturnUnitExterior.lean#L45)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X → X × X → X × X → Prop
```

### [combine](ReturnUnitExterior.lean#L48)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X → X × X → X × X → Prop
```

### [minor_value](ReturnUnitExterior.lean#L51)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.row
        Q e L →
      UnitExterior.row
          Q e M →
        ∃ u,
          Concise.NativeIncidencePlane.Radial Q e u ∧
            UnitExterior.minor
              Q e f L M u
```

### [minor_axis](ReturnUnitExterior.lean#L59)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.minor
        Q e f L M u →
      Concise.NativeIncidencePlane.Radial Q e u
```

### [minor_single](ReturnUnitExterior.lean#L63)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.minor
        Q e f L M u →
      UnitExterior.minor
          Q e f L M v →
        u = v
```

### [minor_zero](ReturnUnitExterior.lean#L71)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.row
          Q e L →
        UnitExterior.minor
          Q e f L L o
```

### [difference_adj](ReturnUnitExterior.lean#L76)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b d →
        Concise.NativeIncidencePlane.Plus Q e f b u a →
          Concise.NativeIncidencePlane.Plus Q e f d v c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [minor_adj](ReturnUnitExterior.lean#L81)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.fst R.fst →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.snd R.snd →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.fst S.fst →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.snd S.snd →
              UnitExterior.minor
                  Q e f L M u →
                UnitExterior.minor
                    Q e f R S v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [minor_scale](ReturnUnitExterior.lean#L89)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.scale
          Q e f a L R →
        UnitExterior.scale
            Q e f b M S →
          UnitExterior.minor
              Q e f L M u →
            Concise.NativeIncidencePlane.Times Q e f a b c →
              Concise.NativeIncidencePlane.Times Q e f c u v →
                UnitExterior.minor
                  Q e f R S v
```

### [scaled](ReturnUnitExterior.lean#L99)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a : X} {L R : X × X},
  UnitExterior.scale
      Q e f a L R →
    UnitExterior.row
      Q e R
```

### [sign_axis](ReturnUnitExterior.lean#L102)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a b c : X}
  {s :
    mg_side
      Q e f},
  mg_sign
      Q e f s a b c →
    Concise.NativeIncidencePlane.Radial Q e c
```

### [combined](ReturnUnitExterior.lean#L106)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X}
  {s :
    mg_side
      Q e f}
  {L M N : X × X},
  UnitExterior.combine
      Q e f s L M N →
    UnitExterior.row
      Q e N
```

### [row_sum](ReturnUnitExterior.lean#L110)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X × X → Prop
```

### [combine_sum](ReturnUnitExterior.lean#L113)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {L M N : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    s.val = e →
      UnitExterior.row_sum
          Q e f L M N →
        UnitExterior.combine
          Q e f s L M N
```

### [sign_sum](ReturnUnitExterior.lean#L116)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j k x y z : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s i j k →
      mg_sign
          Q e f s a b c →
        Concise.NativeIncidencePlane.Plus Q e f i a x →
          Concise.NativeIncidencePlane.Plus Q e f j b y →
            mg_sign
                Q e f s x y z →
              Concise.NativeIncidencePlane.Plus Q e f k c z
```

### [minor_left](ReturnUnitExterior.lean#L123)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X}
  {s :
    mg_side
      Q e f}
  {L M N R : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.combine
          Q e f s L M N →
        UnitExterior.minor
            Q e f L R a →
          UnitExterior.minor
              Q e f M R b →
            mg_sign
                Q e f s a b c →
              UnitExterior.minor
                Q e f N R c
```

### [minor_right](ReturnUnitExterior.lean#L136)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X}
  {s :
    mg_side
      Q e f}
  {L M N R : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.combine
        Q e f s L M N →
      UnitExterior.minor
          Q e f R L a →
        UnitExterior.minor
            Q e f R M b →
          mg_sign
              Q e f s a b c →
            UnitExterior.minor
              Q e f R N c
```

### [regroup](ReturnUnitExterior.lean#L148)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s a b x →
      mg_sign
          Q e f s c d y →
        mg_sign
            Q e f s x y z →
          Concise.NativeIncidencePlane.Plus Q e f a d u →
            Concise.NativeIncidencePlane.Plus Q e f b c v →
              mg_sign
                Q e f s u v z
```

### [mixed](ReturnUnitExterior.lean#L167)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X × X → X × X → X → Prop
```

### [mixed_reverse](ReturnUnitExterior.lean#L170)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.mixed
        Q e f L R M S v →
      UnitExterior.mixed
        Q e f M S L R v
```

### [mixed_sum](ReturnUnitExterior.lean#L175)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {L M N R S T H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.mixed
          Q e f L R M S a →
        UnitExterior.mixed
            Q e f L R N T b →
          UnitExterior.row_sum
              Q e f M N H →
            UnitExterior.row_sum
                Q e f S T J →
              Concise.NativeIncidencePlane.Plus Q e f a b c →
                UnitExterior.mixed
                  Q e f L R H J c
```

### [minor_combine](ReturnUnitExterior.lean#L188)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a d z u v : X}
  {s :
    mg_side
      Q e f}
  {L M N R S T : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.combine
          Q e f s L M N →
        UnitExterior.combine
            Q e f s R S T →
          UnitExterior.minor
              Q e f L R a →
            UnitExterior.minor
                Q e f M S d →
              UnitExterior.mixed
                  Q e f L R M S v →
                Concise.NativeIncidencePlane.Plus Q e f a d u →
                  mg_sign
                      Q e f s u v z →
                    UnitExterior.minor
                      Q e f N T z
```

### [minor_reverse](ReturnUnitExterior.lean#L199)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.minor
          Q e f L M u →
        UnitExterior.minor
            Q e f M L v →
          Concise.NativeIncidencePlane.Plus Q e f u v o
```

### [minor_rank_one](ReturnUnitExterior.lean#L210)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {L R H : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.scale
          Q e f a H L →
        UnitExterior.scale
            Q e f b H R →
          UnitExterior.minor
            Q e f L R o
```

### [mixed_product](ReturnUnitExterior.lean#L218)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X} {L M R S H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.scale
          Q e f a H L →
        UnitExterior.scale
            Q e f b H R →
          UnitExterior.scale
              Q e f c J M →
            UnitExterior.scale
                Q e f d J S →
              UnitExterior.minor
                  Q e f (a, b) (c, d) x →
                UnitExterior.minor
                    Q e f H J y →
                  Concise.NativeIncidencePlane.Times Q e f x y z →
                    UnitExterior.mixed
                      Q e f L R M S z
```

### [two_blocks](ReturnUnitExterior.lean#L237)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X} {L M N R S T H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.scale
          Q e f a H L →
        UnitExterior.scale
            Q e f b H R →
          UnitExterior.scale
              Q e f c J M →
            UnitExterior.scale
                Q e f d J S →
              UnitExterior.row_sum
                  Q e f L M N →
                UnitExterior.row_sum
                    Q e f R S T →
                  UnitExterior.minor
                      Q e f (a, b) (c, d) x →
                    UnitExterior.minor
                        Q e f H J y →
                      Concise.NativeIncidencePlane.Times Q e f x y z →
                        UnitExterior.minor
                          Q e f N T z
```

### [oriented](ReturnUnitExterior.lean#L251)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X → X × X → X → Prop
```

### [wedge](ReturnUnitExterior.lean#L256)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X × X → X × X × X → X × X × X → Prop
```

### [pole](ReturnUnitExterior.lean#L262)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X × X → X × X × X → X × X × X → Prop
```

### [pairing](ReturnUnitExterior.lean#L267)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [oriented_value](ReturnUnitExterior.lean#L271)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      UnitExterior.row
          Q e L →
        UnitExterior.row
            Q e M →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              UnitExterior.oriented
                Q e f s L M u
```

### [oriented_single](ReturnUnitExterior.lean#L277)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X}
  {s :
    mg_side
      Q e f}
  {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.oriented
        Q e f s L M a →
      UnitExterior.oriented
          Q e f s L M b →
        a = b
```

### [oriented_pos](ReturnUnitExterior.lean#L284)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    s.val = e →
      UnitExterior.oriented
          Q e f s L M u →
        UnitExterior.minor
          Q e f L M u
```

### [oriented_neg](ReturnUnitExterior.lean#L292)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidencePlane.Plus Q e f e s.val o →
        UnitExterior.oriented
            Q e f s L M u →
          UnitExterior.minor
            Q e f M L u
```

### [wedge_single](ReturnUnitExterior.lean#L300)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.wedge
        Q e f s A B U →
      UnitExterior.wedge
          Q e f s A B V →
        U = V
```

### [wedge_value](ReturnUnitExterior.lean#L304)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ U,
            hg_vector
                Q e U ∧
              UnitExterior.wedge
                Q e f s A B U
```

### [pole_vector](ReturnUnitExterior.lean#L314)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X}
  {s :
    mg_side
      Q e f}
  {A B U : X × X × X},
  UnitExterior.pole
      Q e f s A B U →
    hg_vector
      Q e U
```

### [pole_unique](ReturnUnitExterior.lean#L318)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.pole
        Q e f s A B U →
      UnitExterior.pole
          Q e f s A B V →
        U = V
```

### [pole_value](ReturnUnitExterior.lean#L326)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ U,
            UnitExterior.pole
                Q e f s A B U ∧
              ∀ (V : X × X × X),
                UnitExterior.pole
                    Q e f s A B V →
                  V = U
```

### [pairing_value](ReturnUnitExterior.lean#L332)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              ∃ u,
                Concise.NativeIncidencePlane.Radial Q e u ∧
                  UnitExterior.pairing
                    Q e f s A B C F u
```

### [pairing_unique](ReturnUnitExterior.lean#L342)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.pairing
        Q e f s A B C F u →
      UnitExterior.pairing
          Q e f s A B C F v →
        u = v
```

### [pairing_adj](ReturnUnitExterior.lean#L352)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.pairing
          Q e f s A B C F u →
        UnitExterior.pairing
            Q e f s C F A B v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

## ReturnUnitGeometry

### [mg_form](ReturnUnitGeometry.lean#L35)

Def · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X × X → X × X × X → X → Prop
```

### [mg_value](ReturnUnitGeometry.lean#L39)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              mg_form
                Q e f s A B u
```

### [mg_unique](ReturnUnitGeometry.lean#L48)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_form
        Q e f s A B u →
      mg_form
          Q e f s A B v →
        u = v
```

### [mg_adj](ReturnUnitGeometry.lean#L58)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_form
        Q e f s A B u →
      mg_form
          Q e f s B A v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [mg_mul_left](ReturnUnitGeometry.lean#L65)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k u v : X}
  {s :
    mg_side
      Q e f}
  {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_form
        Q e f s A B u →
      hg_scale
          Q e f k A C →
        Concise.NativeIncidencePlane.Times Q e f k u v →
          mg_form
            Q e f s C B v
```

### [mg_add_left](ReturnUnitGeometry.lean#L76)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o w u v : X}
  {s :
    mg_side
      Q e f}
  {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_form
        Q e f s A B u →
      mg_form
          Q e f s C B v →
        hg_plus
            Q e f A C U →
          Concise.NativeIncidencePlane.Plus Q e f u v w →
            mg_form
              Q e f s U B w
```

### [mg_project](ReturnUnitGeometry.lean#L89)

Def · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      X →
        mg_side
            Q e f →
          X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [mg_projection](ReturnUnitGeometry.lean#L93)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        mg_form
            Q e f s A B a →
          mg_form
              Q e f s B B v →
            ¬Concise.NativeIncidencePlane.Origin Q v →
              ∃ U W k,
                mg_project
                    Q e f o s A B U W k ∧
                  hg_vector
                      Q e U ∧
                    hg_vector
                        Q e W ∧
                      Concise.NativeIncidencePlane.Times Q e f k v a ∧
                        ∀ (C V : X × X × X) (j : X),
                          mg_project
                              Q e f o s A B C V j →
                            C = U ∧ V = W ∧ j = k
```

### [mg_reflect](ReturnUnitGeometry.lean#L121)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        mg_form
            Q e f s A B a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
            mg_form
              Q e f s B A b
```

### [mg_orthogonal](ReturnUnitGeometry.lean#L127)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X}
  {s :
    mg_side
      Q e f}
  {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e B →
      hg_vector
          Q e U →
        hg_vector
            Q e W →
          mg_project
              Q e f o s A B U W k →
            mg_form
                Q e f s U W o ∧
              mg_form
                Q e f s W U o
```

### [mg_norms](ReturnUnitGeometry.lean#L135)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b k u : X}
  {s :
    mg_side
      Q e f}
  {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e U →
        hg_vector
            Q e W →
          mg_form
              Q e f s A A u →
            mg_form
                Q e f s B A b →
              mg_project
                  Q e f o s A B U W k →
                mg_form
                    Q e f s U W o →
                  mg_form
                      Q e f s W U o →
                    ∃ m r,
                      mg_form
                          Q e f s W W m ∧
                        mg_form
                            Q e f s U U r ∧
                          mg_form
                              Q e f s A W m ∧
                            mg_form
                                Q e f s W A m ∧
                              mg_form
                                  Q e f s A U r ∧
                                mg_form
                                    Q e f s U A r ∧
                                  Concise.NativeIncidencePlane.Times Q e f k b m ∧
                                    Concise.NativeIncidencePlane.Plus Q e f m r u ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          Q e f m m ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          Q e f r r
```

### [mg_split](ReturnUnitGeometry.lean#L161)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        mg_form
            Q e f s A A u →
          mg_form
              Q e f s B B v →
            mg_form
                Q e f s A B a →
              mg_form
                  Q e f s B A b →
                ¬Concise.NativeIncidencePlane.Origin Q v →
                  ∃ U W k m r,
                    mg_project
                        Q e f o s A B U W k ∧
                      (∀ (C V : X × X × X) (j : X),
                          mg_project
                              Q e f o s A B C V j →
                            C = U ∧ V = W ∧ j = k) ∧
                        hg_vector
                            Q e U ∧
                          hg_vector
                              Q e W ∧
                            mg_form
                                Q e f s U W o ∧
                              mg_form
                                  Q e f s W U o ∧
                                mg_form
                                    Q e f s W W m ∧
                                  mg_form
                                      Q e f s U U r ∧
                                    mg_form
                                        Q e f s A W m ∧
                                      mg_form
                                          Q e f s W A m ∧
                                        mg_form
                                            Q e f s A U r ∧
                                          mg_form
                                              Q e f s U A r ∧
                                            Concise.NativeIncidencePlane.Times Q e f k v a ∧
                                              Concise.NativeIncidencePlane.Times Q e f k b m ∧
                                                Concise.NativeIncidencePlane.Plus Q e f m r u ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                      Q e f m m ∧
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                      Q e f r r
```

### [mg_read](ReturnUnitGeometry.lean#L179)

Def · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      X →
        mg_side
            Q e f →
          X × X × X → X × X × X → X → X → Prop
```

### [mg_ratios](ReturnUnitGeometry.lean#L185)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k m u v t : X}
  {s :
    mg_side
      Q e f}
  {q r : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        mg_form
            Q e f s A A u →
          mg_form
              Q e f s B B v →
            mg_form
                Q e f s A B a →
              mg_form
                  Q e f s B A b →
                ¬Concise.NativeIncidencePlane.Origin Q v →
                  Concise.NativeIncidencePlane.Times Q e f k v a →
                    Concise.NativeIncidencePlane.Times Q e f k b m →
                      Concise.NativeIncidencePlane.Plus Q e f m r u →
                        (mg_read
                            Q e f o s A B q t ↔
                          ¬Concise.NativeIncidencePlane.Origin Q u ∧
                            Concise.NativeIncidencePlane.Times Q e f q u r ∧
                              Concise.NativeIncidencePlane.Times Q e f t u m)
```

### [mg_swap](ReturnUnitGeometry.lean#L208)

Theorem · Homogeneous forms and projection readings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X}
  {s :
    mg_side
      Q e f}
  {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_project
        Q e f o s A B U W k →
      mg_project
        Q e f o s A U W U e
```

### [mg_projection_identity](ReturnUnitGeometry.lean#L218)

Theorem · Homogeneous forms and projection readings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k t : X}
  {s :
    mg_side
      Q e f}
  {q r : X} {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_read
        Q e f o s A B q t →
      mg_project
          Q e f o s A B U W k →
        mg_form
            Q e f s U U r →
          ¬Concise.NativeIncidencePlane.Origin Q r →
            mg_read
              Q e f o s A U t q
```

### [mg_mul_right](ReturnUnitGeometry.lean#L235)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k l : X}
  {s :
    mg_side
      Q e f}
  {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      mg_form
          Q e f s A B a →
        hg_scale
            Q e f k B C →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
            Concise.NativeIncidencePlane.Times Q e f a l b →
              mg_form
                Q e f s A C b
```

### [mg_add_right](ReturnUnitGeometry.lean#L244)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o w u v : X}
  {s :
    mg_side
      Q e f}
  {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_vector
            Q e C →
          mg_form
              Q e f s A B u →
            mg_form
                Q e f s A C v →
              hg_plus
                  Q e f B C U →
                Concise.NativeIncidencePlane.Plus Q e f u v w →
                  mg_form
                    Q e f s A U w
```

### [mg_scaled_norm](ReturnUnitGeometry.lean#L255)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k l m : X}
  {s :
    mg_side
      Q e f}
  {A C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      mg_form
          Q e f s A A a →
        hg_scale
            Q e f k A C →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
            Concise.NativeIncidencePlane.Times Q e f k l m →
              Concise.NativeIncidencePlane.Times Q e f a m b →
                mg_form
                  Q e f s C C b
```

### [mg_nonnull](ReturnUnitGeometry.lean#L263)

Theorem · Homogeneous forms and projection readings, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X}
  {s :
    mg_side
      Q e f}
  {A C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      mg_form
          Q e f s A A a →
        hg_scale
            Q e f k A C →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q k →
              ∃ b,
                mg_form
                    Q e f s C C b ∧
                  ¬Concise.NativeIncidencePlane.Origin Q b
```

### [mg_gram](ReturnUnitGeometry.lean#L274)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          mg_form
              Q e f s A A u →
            mg_form
                Q e f s B B v →
              mg_form
                  Q e f s A B a →
                mg_form
                    Q e f s B A b →
                  Concise.NativeIncidencePlane.Times Q e f u v d →
                    Concise.NativeIncidencePlane.Times Q e f a b c →
                      (mg_read
                          Q e f o s A B q t ↔
                        ¬Concise.NativeIncidencePlane.Origin Q d ∧
                          Concise.NativeIncidencePlane.Plus Q e f t q e ∧
                            Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [mg_transpose](ReturnUnitGeometry.lean#L302)

Theorem · Homogeneous forms and projection readings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e U →
            hg_vector
                Q e V →
              mg_form
                  Q e f s A A u →
                mg_form
                    Q e f s B B v →
                  mg_form
                      Q e f s A B a →
                    mg_form
                        Q e f s B A b →
                      mg_form
                          Q e f s U U u →
                        mg_form
                            Q e f s V V v →
                          mg_form
                              Q e f s V U a →
                            mg_form
                                Q e f s U V b →
                              (mg_read
                                  Q e f o s A B q t ↔
                                mg_read
                                  Q e f o s U V q t)
```

### [mg_star_form](ReturnUnitGeometry.lean#L315)

Theorem · Homogeneous forms and projection readings, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X}
  {s :
    mg_side
      Q e f}
  {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A U →
        hg_star
            Q e f B V →
          mg_form
              Q e f s A B a →
            mg_form
              Q e f s V U a
```

### [mg_star_read](ReturnUnitGeometry.lean#L322)

Theorem · Homogeneous forms and projection readings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A U →
        hg_star
            Q e f B V →
          (mg_read
              Q e f o s A B q t ↔
            mg_read
              Q e f o s U V q t)
```

### [mg_scale_projection](ReturnUnitGeometry.lean#L337)

Theorem · Homogeneous forms and projection readings, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k : X}
  {s :
    mg_side
      Q e f}
  {A B C U V W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_project
        Q e f o s A B U W k →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q b →
            ∀ {L M : X × X × X},
              hg_scale
                  Q e f a U L →
                hg_scale
                    Q e f a W M →
                  ∃ j,
                    mg_project
                      Q e f o s C V L M j
```

### [mg_scale_read](ReturnUnitGeometry.lean#L354)

Theorem · Homogeneous forms and projection readings, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q b →
              mg_read
                  Q e f o s A B q t →
                mg_read
                  Q e f o s C V q t
```

### [mg_rescaling](ReturnUnitGeometry.lean#L375)

Theorem · Homogeneous forms and projection readings, Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q b →
              (mg_read
                  Q e f o s A B q t ↔
                mg_read
                  Q e f o s C V q t)
```

### [mg_domain](ReturnUnitGeometry.lean#L383)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          mg_form
              Q e f s A A u →
            mg_form
                Q e f s B B v →
              (¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v ↔
                ∃ q t,
                  mg_read
                      Q e f o s A B q t ∧
                    (∀ (x y : X),
                        mg_read
                            Q e f o s A B x y →
                          x = q ∧ y = t) ∧
                      Concise.NativeIncidencePlane.Plus Q e f q t e ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q q ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t
                              t ∧
                            (Concise.NativeIncidencePlane.Origin Q t ↔
                              mg_form
                                Q e f s A B o))
```

## ReturnUnitLinks

### [mg_link_value](ReturnUnitLinks.lean#L40)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      rf_value
          Q A e x y z →
        (Q x y ↔ z = o)
```

### [mg_link_reciprocal](ReturnUnitLinks.lean#L58)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Reciprocal Q e f c z → (c = o ↔ z = o)
```

### [mg_link_flip](ReturnUnitLinks.lean#L68)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o →
      (po_flip
          Q o x y ↔
        Q t y)
```

### [mg_link_partner](ReturnUnitLinks.lean#L77)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      rf_partner
          Q A e x y z →
        (po_flip
            Q o x y ↔
          z = o)
```

### [mg_link_flip_origin](ReturnUnitLinks.lean#L86)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (x : X),
      Concise.NativeIncidencePlane.Origin
          (po_flip
            Q o)
          x ↔
        Concise.NativeIncidencePlane.Origin Q x
```

### [mg_link_flip_symm](ReturnUnitLinks.lean#L95)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (x y : X),
      po_flip
          Q o x y →
        po_flip
          Q o y x
```

### [mg_link_constant](ReturnUnitLinks.lean#L104)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x z : X} {R : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (x : X), Concise.NativeIncidencePlane.Origin R x ↔ Concise.NativeIncidencePlane.Origin Q x) →
      (∀ {x y z : X},
          Concise.NativeIncidencePlane.Origin Q x ∨ Concise.NativeIncidencePlane.Origin Q y →
            (K x y z ↔ z = e)) →
        (∀ {x y z : X}, K x y z → (R x y ↔ z = o)) →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.ConstantRow K x z ↔ x = o ∧ z = e)
```

### [mg_link_decode](ReturnUnitLinks.lean#L122)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {R : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (x y : X), R x y → R y x) →
      (∀ (x : X), Concise.NativeIncidencePlane.Origin R x ↔ Concise.NativeIncidencePlane.Origin Q x) →
        (∀ (x y : X), ∃ z, K x y z) →
          (∀ {x y z : X},
              Concise.NativeIncidencePlane.Origin Q x ∨ Concise.NativeIncidencePlane.Origin Q y →
                (K x y z ↔ z = e)) →
            (∀ {x y z : X}, K x y z → (R x y ↔ z = o)) →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelEdges K) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
                  (State.Links
                    K)
```

### [mg_links](ReturnUnitLinks.lean#L144)

Theorem · Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
          (State.Links
            (rf_value
              Q A e)) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (po_flip
            Q o)
          (State.Links
            (rf_partner
              Q A e))
```

## ReturnUnitMirror

### [mg_mirror_axis](ReturnUnitMirror.lean#L43)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    gp_axis
      Q e f Q e f (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f)
```

### [mg_mirror_grid](ReturnUnitMirror.lean#L65)

Theorem · Central contacts, isometry counterexample and conjugation, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q
      (gp_grid
        Q e f Q e f (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f))
```

### [mg_mirror](ReturnUnitMirror.lean#L74)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∃ D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
        D e e ∧
          ∀ {x y : X},
            Concise.NativeIncidencePlane.Radial Q e x →
              D x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y
```

### [mg_mirror_skew](ReturnUnitMirror.lean#L81)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      ∃ j,
        State.AxialPhase
            Q e f o j ∧
          i ≠ j ∧
            Concise.NativeIncidencePlane.Plus Q e f i j o ∧
              gp_grid
                  Q e f Q e f
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f) i j ∧
                gp_grid
                  Q e f Q e f
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f) j i
```

### [mg_mirror_phase](ReturnUnitMirror.lean#L92)

Theorem · Central contacts, isometry counterexample and conjugation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    rf_law
        Q e o →
      ∃ D,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D e e ∧
            (∀ {x y : X},
                Concise.NativeIncidencePlane.Radial Q e x →
                  D x y →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y) ∧
              ∃ i j,
                State.AxialPhase
                    Q e f o i ∧
                  State.AxialPhase
                      Q e f o j ∧
                    i ≠ j ∧ Concise.NativeIncidencePlane.Plus Q e f i j o ∧ D i j ∧ D j i
```

## ReturnUnitNegation

### [mg_identity_center](ReturnUnitNegation.lean#L33)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} (Q : X → X → Prop),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q Eq ∧
    ∀ (D : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        ∀ {x u v a b : X},
          x = u → D x v → D u a → v = b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [mg_negation_natural](ReturnUnitNegation.lean#L42)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {o x y : X} {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {O X' Y' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G o O →
      G x X' →
        G y Y' →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum R X' Y' O)
```

### [mg_negation_center](ReturnUnitNegation.lean#L49)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q fun x y =>
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o) ∧
      ∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
          ∀ {x u v a b : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x u o →
              D x v →
                D u a →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q v b o →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b
```

### [mg_negation_involution](ReturnUnitNegation.lean#L59)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z o →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x
```

### [mg_negation_fixed](ReturnUnitNegation.lean#L65)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ↔ x = o)
```

### [mg_negation_distinct](ReturnUnitNegation.lean#L88)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∃ y,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e y o ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e y
```

## ReturnUnitOpposite

### [mg_opposite](ReturnUnitOpposite.lean#L53)

Def · Unmarked operation on binary incidence, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [mg_other](ReturnUnitOpposite.lean#L56)

Def · Unmarked operation on binary incidence, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [mg_flip_seed](ReturnUnitOpposite.lean#L59)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      cf_seed
        Q e o (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e)
```

### [mg_law_on_names](ReturnUnitOpposite.lean#L63)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      mg_center_law
          Q o ∧
        ∃ v,
          po_neg
              Q o e v ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e v
```

### [mg_negative](ReturnUnitOpposite.lean#L91)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (mg_opposite
          Q)
        (po_neg
          Q o)
```

### [mg_other_eq](ReturnUnitOpposite.lean#L102)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (mg_other
          Q)
        (po_flip
          Q o)
```

### [mg_other_axis](ReturnUnitOpposite.lean#L108)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      State.DistinctAxis
          Q e →
        State.DistinctAxis
          (mg_other
            Q)
          e
```

### [mg_returned](ReturnUnitOpposite.lean#L125)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      ∃ N,
        sgl_frame
            (mg_other
              Q)
            e o N ∧
          ∀ (D : X → X → Prop),
            pmv_pair
                (mg_other
                  Q)
                D D →
              sgl_row
                (mg_other
                  Q)
                e D
```

### [mg_again](ReturnUnitOpposite.lean#L145)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum
      (mg_other
        Q)
```

### [mg_involutive](ReturnUnitOpposite.lean#L150)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
      (mg_other
        (mg_other
          Q))
      Q
```

### [mg_symmetries](ReturnUnitOpposite.lean#L161)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q D : X → X → Prop},
  Concise.ContactInput.datum Q →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (mg_other
          Q)
        (mg_other
          Q)
        D ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D)
```

### [mg_distinct](ReturnUnitOpposite.lean#L171)

Theorem · Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
        (mg_other
          Q)
```

## ReturnUnitPole

### [oriented_adj](ReturnUnitPole.lean#L38)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.fst R.fst →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.snd R.snd →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.fst S.fst →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.snd S.snd →
              UnitExterior.oriented
                  Q e f s L M u →
                UnitExterior.oriented
                    Q e f s R S v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [wedge_adj](ReturnUnitPole.lean#L46)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A C →
        hg_star
            Q e f B F →
          UnitExterior.wedge
              Q e f s A B U →
            UnitExterior.wedge
                Q e f s C F V →
              hg_star
                Q e f U V
```

### [mixed_oriented](ReturnUnitPole.lean#L56)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X}
  {s :
    mg_side
      Q e f}
  {L M R S H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.scale
          Q e f a H L →
        UnitExterior.scale
            Q e f b H R →
          UnitExterior.scale
              Q e f c J M →
            UnitExterior.scale
                Q e f d J S →
              UnitExterior.oriented
                  Q e f s (a, b) (c, d) x →
                UnitExterior.oriented
                    Q e f s H J y →
                  Concise.NativeIncidencePlane.Times Q e f x y z →
                    UnitExterior.mixed
                      Q e f L R M S z
```

### [slot_times](ReturnUnitPole.lean#L66)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b c →
      hg_slot
          Q e f a b u →
        Concise.NativeIncidencePlane.Times Q e f a c u
```

### [split_row](ReturnUnitPole.lean#L71)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X}
  {s :
    mg_side
      Q e f}
  {A C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_star
        Q e f C U →
      hg_star
          Q e f F V →
        mg_form
            Q e f s A C i →
          mg_form
              Q e f s A F j →
            ∃ L M N H,
              UnitExterior.scale
                  Q e f A.fst (U.fst, V.fst) L ∧
                UnitExterior.scale
                    Q e f A.snd.fst (U.snd.fst, V.snd.fst) M ∧
                  UnitExterior.scale
                      Q e f A.snd.snd (U.snd.snd, V.snd.snd) N ∧
                    UnitExterior.row_sum
                        Q e f M N H ∧
                      UnitExterior.combine
                        Q e f s L H (i, j)
```

### [cauchy_binet](ReturnUnitPole.lean#L83)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              UnitExterior.wedge
                  Q e f s A B U →
                UnitExterior.wedge
                    Q e f s C F V →
                  mg_form
                      Q e f s U V u →
                    UnitExterior.pairing
                      Q e f s A B C F u
```

### [mixed_lagrange](ReturnUnitPole.lean#L110)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              UnitExterior.pole
                  Q e f s A B U →
                UnitExterior.pole
                    Q e f s C F V →
                  (mg_form
                      Q e f s U V u ↔
                    UnitExterior.pairing
                      Q e f s C F A B u)
```

### [pole_norm](ReturnUnitPole.lean#L123)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          UnitExterior.pole
              Q e f s A B U →
            (mg_form
                Q e f s U U u ↔
              UnitExterior.pairing
                Q e f s A B A B u)
```

### [polar](ReturnUnitPole.lean#L130)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      X →
        mg_side
            Q e f →
          X × X × X → X × X × X → X × X × X → X × X × X → X → X → Prop
```

### [eta](ReturnUnitPole.lean#L135)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [polar_iff](ReturnUnitPole.lean#L140)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.pole
        Q e f s A B U →
      UnitExterior.pole
          Q e f s C F V →
        (UnitExterior.polar
            Q e f o s A B C F q t ↔
          mg_read
            Q e f o s U V q t)
```

### [exterior_modulus_eq_pole_modulus](ReturnUnitPole.lean#L148)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v t : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              UnitExterior.pole
                  Q e f s A B U →
                UnitExterior.pole
                    Q e f s C F V →
                  mg_form
                      Q e f s U U u →
                    mg_form
                        Q e f s V V v →
                      mg_form
                          Q e f s U V a →
                        mg_form
                            Q e f s V U b →
                          Concise.NativeIncidencePlane.Times Q e f u v d →
                            Concise.NativeIncidencePlane.Times Q e f a b c →
                              (UnitExterior.eta
                                  Q e f s A B C F t ↔
                                ¬Concise.NativeIncidencePlane.Origin Q d ∧
                                  Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [polarLineSpread_formula](ReturnUnitPole.lean#L169)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              (UnitExterior.polar
                  Q e f o s A B C F q t ↔
                UnitExterior.eta
                    Q e f s A B C F t ∧
                  Concise.NativeIncidencePlane.Plus Q e f t q e)
```

### [line_domain](ReturnUnitPole.lean#L187)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X}
  {s :
    mg_side
      Q e f}
  {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              UnitExterior.pairing
                  Q e f s A B A B u →
                UnitExterior.pairing
                    Q e f s C F C F v →
                  (¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v ↔
                    ∃ q t,
                      UnitExterior.polar
                          Q e f o s A B C F q t ∧
                        (∀ (i j : X),
                            UnitExterior.polar
                                Q e f o s A B C F i j →
                              i = q ∧ j = t) ∧
                          Concise.NativeIncidencePlane.Plus Q e f q t e ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q
                                q ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f
                                t t)
```

### [apply_row](ReturnUnitPole.lean#L207)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X → X → X → X → Prop
```

### [transform](ReturnUnitPole.lean#L210)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X × X × X → X × X × X → X × X × X → X × X × X → Prop
```

### [apply_value](ReturnUnitPole.lean#L215)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.row
        Q e R →
      UnitExterior.row
          Q e S →
        Concise.NativeIncidencePlane.Radial Q e a →
          Concise.NativeIncidencePlane.Radial Q e b →
            ∃ i j,
              UnitExterior.apply_row
                Q e f R S a b i j
```

### [change_value](ReturnUnitPole.lean#L226)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    UnitExterior.row
        Q e R →
      UnitExterior.row
          Q e S →
        hg_vector
            Q e A →
          hg_vector
              Q e B →
            ∃ C F,
              UnitExterior.transform
                Q e f R S A B C F
```

### [change_minor](ReturnUnitPole.lean#L234)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k l u v t : X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.apply_row
          Q e f R S a b i j →
        UnitExterior.apply_row
            Q e f R S c d k l →
          UnitExterior.minor
              Q e f R S t →
            UnitExterior.minor
                Q e f (a, b) (c, d) u →
              Concise.NativeIncidencePlane.Times Q e f t u v →
                UnitExterior.minor
                  Q e f (i, j) (k, l) v
```

### [change_oriented](ReturnUnitPole.lean#L246)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k l u v t : X}
  {s :
    mg_side
      Q e f}
  {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.apply_row
          Q e f R S a b i j →
        UnitExterior.apply_row
            Q e f R S c d k l →
          UnitExterior.minor
              Q e f R S t →
            UnitExterior.oriented
                Q e f s (a, b) (c, d) u →
              Concise.NativeIncidencePlane.Times Q e f t u v →
                UnitExterior.oriented
                  Q e f s (i, j) (k, l) v
```

### [change_wedge](ReturnUnitPole.lean#L255)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.transform
          Q e f R S A B C F →
        UnitExterior.minor
            Q e f R S t →
          UnitExterior.wedge
              Q e f s A B U →
            hg_scale
                Q e f t U V →
              UnitExterior.wedge
                Q e f s C F V
```

### [input_covariance](ReturnUnitPole.lean#L264)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X}
  {s :
    mg_side
      Q e f}
  {A B C F U V : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.transform
          Q e f R S A B C F →
        UnitExterior.minor
            Q e f R S t →
          UnitExterior.pole
              Q e f s A B U →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t x →
              hg_scale
                  Q e f x U V →
                UnitExterior.pole
                  Q e f s C F V
```

### [changed_pole](ReturnUnitPole.lean#L274)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X}
  {s :
    mg_side
      Q e f}
  {A B C F U : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.transform
          Q e f R S A B C F →
        UnitExterior.minor
            Q e f R S t →
          UnitExterior.pole
              Q e f s A B U →
            ¬Concise.NativeIncidencePlane.Origin Q t →
              ∃ V x,
                UnitExterior.pole
                    Q e f s C F V ∧
                  hg_scale
                      Q e f x U V ∧
                    ¬Concise.NativeIncidencePlane.Origin Q x
```

### [polarLineSpread_basis_change](ReturnUnitPole.lean#L284)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C F : X × X × X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {A' B' C' F' : X × X × X},
        hg_vector
            Q e A →
          hg_vector
              Q e B →
            hg_vector
                Q e C →
              hg_vector
                  Q e F →
                UnitExterior.transform
                    Q e f R S A B A' B' →
                  UnitExterior.minor
                      Q e f R S a →
                    ¬Concise.NativeIncidencePlane.Origin Q a →
                      UnitExterior.transform
                          Q e f L M C F C' F' →
                        UnitExterior.minor
                            Q e f L M b →
                          ¬Concise.NativeIncidencePlane.Origin Q b →
                            (UnitExterior.polar
                                Q e f o s A B C F q t ↔
                              UnitExterior.polar
                                Q e f o s A' B' C' F' q t)
```

## ReturnUnitRadial

### [mg_valid](ReturnUnitRadial.lean#L35)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y u v : X}
  {s :
    mg_side
      Q e f},
  State.Start
      Q e f o →
    mg_affine
        Q e f s x x u →
      mg_affine
          Q e f s y y v →
        (¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v ↔
          ∃ q t,
            mg_measure
                Q e f s x y q t ∧
              (∀ (a b : X),
                  mg_measure
                      Q e f s x y a b →
                    a = q ∧ b = t) ∧
                Concise.NativeIncidencePlane.Plus Q e f q t e ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q q ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t ∧
                      (Concise.NativeIncidencePlane.Origin Q t ↔
                        mg_affine
                          Q e f s x y o))
```

### [mg_zero_value](ReturnUnitRadial.lean#L56)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y o →
      mg_affine
        Q e f s x y e
```

### [mg_origin](ReturnUnitRadial.lean#L61)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f)
      (x : X),
      mg_affine
          Q e f s x o e ∧
        mg_affine
          Q e f s o x e
```

### [mg_radial](ReturnUnitRadial.lean#L70)

Theorem · Positive domain, boundary and exterior, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u t : X}
  {s :
    mg_side
      Q e f}
  {q : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_affine
        Q e f s x x u →
      (mg_measure
          Q e f s x o q t ↔
        ¬Concise.NativeIncidencePlane.Origin Q u ∧
          Concise.NativeIncidencePlane.Plus Q e f t q e ∧ Concise.NativeIncidencePlane.Times Q e f t u e)
```

### [mg_response](ReturnUnitRadial.lean#L80)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X}
  {s :
    mg_side
      Q e f}
  {q n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
      mg_measure
          Q e f s x o q t →
        ¬Concise.NativeIncidencePlane.Origin Q t ∧
          ∃ b,
            Concise.NativeIncidencePlane.Times Q e f s.val n b ∧
              Concise.NativeIncidencePlane.Times Q e f t b q
```

### [mg_recover](ReturnUnitRadial.lean#L95)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o m x y t : X}
  {s :
    mg_side
      Q e f}
  {q n : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y m →
        mg_measure
            Q e f s x o q t →
          mg_measure
              Q e f s y o q t →
            n = m
```

### [mg_separate](ReturnUnitRadial.lean#L106)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X}
  {s :
    mg_side
      Q e f}
  {q n : X},
  State.Start
      Q e f o →
    ∀
      {s' :
        mg_side
          Q e f},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
        ¬Concise.NativeIncidencePlane.Origin Q n →
          mg_measure
              Q e f s x o q t →
            mg_measure
                Q e f s' x o q t →
              s = s'
```

## ReturnUnitResponse

### [mg_response_form](ReturnUnitResponse.lean#L52)

Def · Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → X → X → X → Prop
```

### [mg_response_scalar](ReturnUnitResponse.lean#L55)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    ∀
      {r :
        mg_side
          Q e f},
      (∀ (x : X), ∃ y, M x y) →
        (∀ {x y : X},
            M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
            (mg_response_form
              Q e f M)
            (mg_affine
              Q e f r)
```

### [mg_canonical](ReturnUnitResponse.lean#L71)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∃ l r,
      l.val = e ∧
        Concise.NativeIncidencePlane.Plus Q e f e r.val o ∧
          l ≠ r ∧
            (∀
                (t :
                  mg_side
                    Q e f),
                t = l ∨ t = r) ∧
              (∀ {x y : X},
                  x = y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e l.val x y) ∧
                ∀ {x y : X},
                  po_neg
                      Q o x y →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y
```

### [mg_response_exhaustive](ReturnUnitResponse.lean#L91)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (M : X → X → Prop),
      mg_center
          Q M →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
            (mg_response_form
              Q e f M)
            (mg_response_form
              Q e f Eq) ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
            (mg_response_form
              Q e f M)
            (mg_response_form
              Q e f
              (po_neg
                Q o))
```

## ReturnUnitSelected

### [mg_selected](ReturnUnitSelected.lean#L51)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      ∃ l m,
        l.val = e ∧
          Concise.NativeIncidencePlane.Plus Q e f e m.val o ∧
            l ≠ m ∧
              (∀
                  (t :
                    mg_side
                      Q e f),
                  t = l ∨ t = m) ∧
                mg_center
                    Q
                    (mg_opposite
                      Q) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                      (mg_response_form
                        Q e f Eq)
                      (mg_affine
                        Q e f l) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                        (mg_response_form
                          Q e f
                          (mg_opposite
                            Q))
                        (mg_affine
                          Q e f m) ∧
                      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                            (mg_affine
                              Q e f l)
                            (mg_affine
                              Q e f m) ∧
                        ∀ (H : X → X → Prop),
                          mg_center
                              Q H →
                            ∃ t,
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                  (mg_response_form
                                    Q e f H)
                                  (mg_affine
                                    Q e f t) ∧
                                ∀
                                  (u :
                                    mg_side
                                      Q e f),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                      (mg_response_form
                                        Q e f H)
                                      (mg_affine
                                        Q e f u) →
                                    u = t
```

## ReturnUnitSignActions

### [mg_central_sign_action](ReturnUnitSignActions.lean#L41)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (r :
        mg_side
          Q e f),
      (∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y) →
        (∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∨
          ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y o
```

### [mg_central_signs_iff](ReturnUnitSignActions.lean#L60)

Theorem · Classifying maps that commute with all self-bridges

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      (mg_central
            Q e M ∧
          mg_central_contacts
              Q M ∧
            mg_central_involutive
              Q M ↔
        ∃ r,
          ∀ {x y : X}, M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y)
```

### [mg_central_sign_unique](ReturnUnitSignActions.lean#L78)

Theorem · Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (x : X), ∃ y, M x y) →
      ∀
        (r t :
          mg_side
            Q e f),
        (∀ {x y : X},
            M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y) →
          (∀ {x y : X},
              M x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e t.val x y) →
            r = t
```

### [mg_central_sign_realized](ReturnUnitSignActions.lean#L86)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀
      (r :
        mg_side
          Q e f),
      ∃ M,
        (∀ (x : X), ∃ y, M x y) ∧
          mg_central
              Q e M ∧
            mg_central_contacts
                Q M ∧
              mg_central_involutive
                  Q M ∧
                ∀ (x y : X),
                  M x y ↔ Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e r.val x y
```

## ReturnUnitSigns

### [mg_side](ReturnUnitSigns.lean#L33)

Abbrev · Roots of the recovered unit, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} → (X → X → Prop) → X → X → Type
```

### [mg_sign](ReturnUnitSigns.lean#L35)

Def · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f : X) →
      mg_side
          Q e f →
        X → X → X → Prop
```

### [mg_cases](ReturnUnitSigns.lean#L38)

Theorem · Roots of the recovered unit, Classifying maps that commute with all self-bridges, Second polarity, involution and common symmetries, Exactly two relations for fixed solution tables, Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      s.val = e ∨ Concise.NativeIncidencePlane.Plus Q e f e s.val o
```

### [mg_sides_spine](ReturnUnitSigns.lean#L44)

Theorem · Roots of the recovered unit, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∃ l r,
      l.val = e ∧
        Concise.NativeIncidencePlane.Plus Q e f e r.val o ∧
          l ≠ r ∧
            ∀
              (z :
                mg_side
                  Q e f),
              z = l ∨ z = r
```

### [mg_sides](ReturnUnitSigns.lean#L56)

Theorem · Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∃ l r,
      l.val = e ∧
        Concise.NativeIncidencePlane.Plus Q e f e r.val o ∧
          l ≠ r ∧
            ∀
              (z :
                mg_side
                  Q e f),
              z = l ∨ z = r
```

### [mg_pos](ReturnUnitSigns.lean#L62)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    s.val = e →
      (mg_sign
          Q e f s a b u ↔
        Concise.NativeIncidencePlane.Plus Q e f a b u)
```

### [mg_neg](ReturnUnitSigns.lean#L74)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e s.val o →
      (mg_sign
          Q e f s a b u ↔
        Concise.NativeIncidencePlane.Plus Q e f b u a)
```

### [mg_sign_value](ReturnUnitSigns.lean#L88)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Radial Q e b →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              mg_sign
                Q e f s a b u
```

### [mg_sign_unique](ReturnUnitSigns.lean#L95)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s a b u →
      mg_sign
          Q e f s a b v →
        u = v
```

### [mg_sign_adj](ReturnUnitSigns.lean#L102)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b d →
        mg_sign
            Q e f s a b u →
          mg_sign
              Q e f s c d v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [mg_sign_mul](ReturnUnitSigns.lean#L114)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d k u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s a b u →
      Concise.NativeIncidencePlane.Times Q e f k a c →
        Concise.NativeIncidencePlane.Times Q e f k b d →
          Concise.NativeIncidencePlane.Times Q e f k u v →
            mg_sign
              Q e f s c d v
```

### [mg_sign_add](ReturnUnitSigns.lean#L121)

Theorem · Homogeneous forms and projection readings, Positive domain, boundary and exterior, Signed pole, exterior pairing and polar-line spread, Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y w u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s a b u →
      mg_sign
          Q e f s c d v →
        Concise.NativeIncidencePlane.Plus Q e f a c x →
          Concise.NativeIncidencePlane.Plus Q e f b d y →
            Concise.NativeIncidencePlane.Plus Q e f u v w →
              mg_sign
                Q e f s x y w
```

## ReturnUnitSpread

### [plain_wedge](ReturnUnitSpread.lean#L41)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X × X → X × X × X → X × X × X → Prop
```

### [volume](ReturnUnitSpread.lean#L48)

Def · Signed pole, exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [volume_value](ReturnUnitSpread.lean#L52)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_vector
            Q e C →
          ∃ u,
            UnitExterior.volume
              Q e f A B C u
```

### [volume_riesz](ReturnUnitSpread.lean#L65)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      UnitExterior.pole
          Q e f s A B U →
        UnitExterior.volume
            Q e f A B C u →
          mg_form
            Q e f s C U u
```

### [corrected_riesz](ReturnUnitSpread.lean#L89)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}
  {s :
    mg_side
      Q e f}
  {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            UnitExterior.pole
                Q e f s A B U →
              (mg_form
                  Q e f s C U u ↔
                UnitExterior.volume
                  Q e f A B C u)
```

### [swap_triple](ReturnUnitSpread.lean#L95)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j k : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidencePlane.Times Q e f b c i →
        Concise.NativeIncidencePlane.Times Q e f a c j →
          Concise.NativeIncidencePlane.Times Q e f a i k → Concise.NativeIncidencePlane.Times Q e f b j k
```

### [cyclic_zero](ReturnUnitSpread.lean#L101)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d h i j k x y z w u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {g : X},
        UnitExterior.minor
            Q e f (b, h) (c, g) i →
          UnitExterior.minor
              Q e f (c, g) (a, d) j →
            UnitExterior.minor
                Q e f (a, d) (b, h) k →
              Concise.NativeIncidencePlane.Times Q e f a i x →
                Concise.NativeIncidencePlane.Times Q e f b j y →
                  Concise.NativeIncidencePlane.Times Q e f c k z →
                    Concise.NativeIncidencePlane.Plus Q e f y z w →
                      Concise.NativeIncidencePlane.Plus Q e f x w u → u = o
```

### [reverse_columns](ReturnUnitSpread.lean#L119)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a b c d u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
    UnitExterior.minor
        Q e f (a, b) (c, d) u →
      UnitExterior.minor
        Q e f (d, c) (b, a) u
```

### [incident](ReturnUnitSpread.lean#L124)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          UnitExterior.pole
              Q e f s A B U →
            mg_form
                Q e f s A U o ∧
              mg_form
                Q e f s B U o
```

### [slot_zero](ReturnUnitSpread.lean#L137)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
      hg_slot
        Q e f o a o
```

### [slot_unit](ReturnUnitSpread.lean#L140)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
      hg_slot
        Q e f e a b
```

### [coordinate_forms](ReturnUnitSpread.lean#L143)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀
      (s :
        mg_side
          Q e f),
      hg_star
          Q e f U W →
        mg_form
            Q e f s (e, o, o) U W.fst ∧
          ∃ y z,
            mg_sign
                Q e f s o W.snd.fst y ∧
              mg_sign
                  Q e f s o W.snd.snd z ∧
                mg_form
                    Q e f s (o, e, o) U y ∧
                  mg_form
                    Q e f s (o, o, e) U z
```

### [sign_cancel](ReturnUnitSpread.lean#L159)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X}
  {s :
    mg_side
      Q e f},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    mg_sign
        Q e f s o a u →
      mg_sign
          Q e f s o b v →
        u = v → a = b
```

### [right_nondegenerate](ReturnUnitSpread.lean#L168)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e U →
      hg_vector
          Q e V →
        (∀ (C : X × X × X) (u : X),
            hg_vector
                Q e C →
              mg_form
                  Q e f s C U u →
                mg_form
                  Q e f s C V u) →
          U = V
```

### [riesz_iff_pole](ReturnUnitSpread.lean#L185)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {s :
    mg_side
      Q e f}
  {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e U →
            ((∀ (C : X × X × X) (u : X),
                hg_vector
                    Q e C →
                  UnitExterior.volume
                      Q e f A B C u →
                    mg_form
                      Q e f s C U u) ↔
              UnitExterior.pole
                Q e f s A B U)
```

### [polarLineSpread_volume_independent](ReturnUnitSpread.lean#L198)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X}
  {s :
    mg_side
      Q e f}
  {q : X} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {U' V' : X × X × X},
        UnitExterior.pole
            Q e f s A B U →
          UnitExterior.pole
              Q e f s C F V →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              ¬Concise.NativeIncidencePlane.Origin Q a →
                hg_scale
                    Q e f b U U' →
                  hg_scale
                      Q e f b V V' →
                    (UnitExterior.polar
                        Q e f o s A B C F q t ↔
                      mg_read
                        Q e f o s U' V' q t)
```

### [exterior_from_return](ReturnUnitSpread.lean#L208)

Theorem · Signed pole, exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ Y R E I O,
      cor_chart
          Q R E I O ∧
        (∃ l r,
            l.val = E ∧
              Concise.NativeIncidencePlane.Plus R E I E r.val O ∧
                l ≠ r ∧
                  (∀
                      (z :
                        mg_side
                          R E I),
                      z = l ∨ z = r) ∧
                    (∀ (x y z : Y),
                        rf_value
                            R
                            (State.Deflect
                              R E)
                            E x y z ↔
                          ∃ a b,
                            mg_affine
                                R E I l x y a ∧
                              Concise.NativeIncidencePlane.Times R E I a a b ∧
                                Concise.NativeIncidencePlane.Times R E I a b z) ∧
                      ∀ (x y z : Y),
                        rf_partner
                            R
                            (State.Deflect
                              R E)
                            E x y z ↔
                          ∃ a b c,
                            mg_affine
                                R E I r x y a ∧
                              Concise.NativeIncidencePlane.Times R E I a a b ∧
                                Concise.NativeIncidencePlane.Times R E I a b c ∧
                                  Concise.NativeIncidencePlane.Reciprocal R E I c z) ∧
          (∀ (x y : Y),
              ∃ a b c d,
                Concise.NativeIncidencePlane.Grid R E I a b x ∧
                  Concise.NativeIncidencePlane.Grid R E I c d y ∧
                    ∀
                      (s :
                        mg_side
                          R E I)
                      (q t : Y),
                      mg_measure
                          R E I s x y q t ↔
                        mg_read
                          R E I O s (E, a, b) (E, c, d) q t) ∧
            (∀
                (s :
                  mg_side
                    R E I)
                (A B : Y × Y × Y),
                hg_vector
                    R E A →
                  hg_vector
                      R E B →
                    ∃ U,
                      UnitExterior.pole
                          R E I s A B U ∧
                        hg_vector
                            R E U ∧
                          (∀ (V : Y × Y × Y),
                              UnitExterior.pole
                                  R E I s A B V →
                                V = U) ∧
                            (∀ (V : Y × Y × Y),
                                hg_vector
                                    R E V →
                                  (∀ (C : Y × Y × Y) (u : Y),
                                      hg_vector
                                          R E C →
                                        UnitExterior.volume
                                            R E I A B C u →
                                          mg_form
                                            R E I s C V u) →
                                    V = U) ∧
                              mg_form
                                  R E I s A U O ∧
                                mg_form
                                    R E I s B U O ∧
                                  (∀ (C : Y × Y × Y) (u : Y),
                                      hg_vector
                                          R E C →
                                        (mg_form
                                            R E I s C U u ↔
                                          UnitExterior.volume
                                            R E I A B C u)) ∧
                                    ∀ (u : Y),
                                      mg_form
                                          R E I s U U u ↔
                                        UnitExterior.pairing
                                          R E I s A B A B u) ∧
              ∀
                (s :
                  mg_side
                    R E I)
                (A B C F : Y × Y × Y),
                hg_vector
                    R E A →
                  hg_vector
                      R E B →
                    hg_vector
                        R E C →
                      hg_vector
                          R E F →
                        (∃ a,
                            UnitExterior.pairing
                                R E I s A B C F a ∧
                              ∀ (b : Y),
                                UnitExterior.pairing
                                    R E I s A B C F b →
                                  b = a) ∧
                          (∀ (U V : Y × Y × Y) (a : Y),
                              UnitExterior.pole
                                  R E I s A B U →
                                UnitExterior.pole
                                    R E I s C F V →
                                  (mg_form
                                      R E I s U V a ↔
                                    UnitExterior.pairing
                                      R E I s C F A B a)) ∧
                            (∀ (q t : Y),
                                UnitExterior.polar
                                    R E I O s A B C F q t ↔
                                  UnitExterior.eta
                                      R E I s A B C F t ∧
                                    Concise.NativeIncidencePlane.Plus R E I t q E) ∧
                              (∀ (u v : Y),
                                  UnitExterior.pairing
                                      R E I s A B A B u →
                                    UnitExterior.pairing
                                        R E I s C F C F v →
                                      (¬Concise.NativeIncidencePlane.Origin R u ∧
                                          ¬Concise.NativeIncidencePlane.Origin R v ↔
                                        ∃ q t,
                                          UnitExterior.polar
                                              R E I O s A B C F q t ∧
                                            (∀ (i j : Y),
                                                UnitExterior.polar
                                                    R E I O s A B C F i j →
                                                  i = q ∧ j = t) ∧
                                              Concise.NativeIncidencePlane.Plus R E I q t E ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                    R E I q q ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                    R E I t t)) ∧
                                ∀ (L M J N : Y × Y) (A' B' C' F' : Y × Y × Y) (a b q t : Y),
                                  UnitExterior.transform
                                      R E I L M A B A' B' →
                                    UnitExterior.minor
                                        R E I L M a →
                                      ¬Concise.NativeIncidencePlane.Origin R a →
                                        UnitExterior.transform
                                            R E I J N C F C' F' →
                                          UnitExterior.minor
                                              R E I J N b →
                                            ¬Concise.NativeIncidencePlane.Origin R b →
                                              (UnitExterior.polar
                                                  R E I O s A B C F q t ↔
                                                UnitExterior.polar
                                                  R E I O s A' B' C' F' q t)
```

## ReturnUnitSynthesis

### [mg_from_input](ReturnUnitSynthesis.lean#L53)

Theorem · Central actions, same original tables and measurement domains

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e o K L Y R G E F O l r,
      mg_center_law
          Q o ∧
        rf_solution
            Q e K L ∧
          rf_solution
              (mg_other
                Q)
              e K L ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∨
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                  (po_flip
                    R O)
                  G) ∧
              G e E ∧
                G o O ∧
                  State.Start
                      R E F O ∧
                    cor_roots
                        R E F ∧
                      l.val = E ∧
                        Concise.NativeIncidencePlane.Plus R E F E r.val O ∧
                          l ≠ r ∧
                            (∀
                                (i :
                                  mg_side
                                    R E F),
                                i = l ∨ i = r) ∧
                              (∀ (H : Y → Y → Prop),
                                  mg_center
                                      R H →
                                    ∃ i,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                          (mg_response_form
                                            R E F H)
                                          (mg_affine
                                            R E F i) ∧
                                        ∀
                                          (j :
                                            mg_side
                                              R E F),
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                              (mg_response_form
                                                R E F H)
                                              (mg_affine
                                                R E F j) →
                                            j = i) ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                    (mg_response_form
                                      R E F Eq)
                                    (mg_affine
                                      R E F l) ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                      (mg_response_form
                                        R E F
                                        (mg_opposite
                                          R))
                                      (mg_affine
                                        R E F r) ∧
                                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                          (mg_affine
                                            R E F l)
                                          (mg_affine
                                            R E F r) ∧
                                      (ir_carry
                                          G K fun x y z =>
                                          ∃ a b,
                                            mg_affine
                                                R E F l x y a ∧
                                              Concise.NativeIncidencePlane.Times R E F a a b ∧
                                                Concise.NativeIncidencePlane.Times R E F a b z) ∧
                                        (ir_carry
                                            G L fun x y z => ∃ a b, ⋯) ∧
                                          (∀
                                              (i :
                                                mg_side
                                                  R E F)
                                              (x y a b c d q t : Y),
                                              Concise.NativeIncidencePlane.Grid R E F a b x →
                                                Concise.NativeIncidencePlane.Grid R E F c d y →
                                                  (mg_measure
                                                      R E F i x y q t ↔
                                                    mg_read
                                                      R E F O i (E, a, b) (E, c, d) q t)) ∧
                                            (∀ (A B : Y × Y × Y),
                                                hg_vector
                                                    R E A →
                                                  hg_vector
                                                      R E B →
                                                    (A ≠ (O, O, O) ∧ B ≠ (O, O, O) ↔ ⋯)) ∧
                                              (∀ (x n : Y),
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                                                      R E x x n →
                                                    ⋯ ∧ ⋯) ∧
                                                (∀
                                                    (i :
                                                      mg_side
                                                        R E F)
                                                    (x y n m q t : Y), ⋯) ∧
                                                  ∀
                                                    (i j :
                                                      mg_side
                                                        R E F)
                                                    (x n q t : Y), ⋯
```

