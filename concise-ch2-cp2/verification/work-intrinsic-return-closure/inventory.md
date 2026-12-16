# Local declarations

The 122 named theorems and 4 definitions in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnPureAction

### [pure_act_form](ReturnPureAction.lean#L50)

Def · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [pure_act_form_value](ReturnPureAction.lean#L53)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (x y : X),
      ∃ a,
        pure_act_form
          Q e x y a
```

### [pure_act_factor](ReturnPureAction.lean#L59)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j x y t : X} {A : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        rf_rule
            Q A →
          A x y e i →
            A x y f j →
              pure_act_form
                  Q e x y t →
                Concise.NativeIncidenceDiagram.Area Q e f i j t
```

### [pure_act_readout](ReturnPureAction.lean#L89)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {A : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        rf_rule
            Q A →
          (ev_measure
              Q (A x y) e z ↔
            pure_act_form
              Q e x y z)
```

### [pure_act_contact_level](ReturnPureAction.lean#L99)

Theorem · The exact action and its two readings, A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      pure_act_form
          Q e x y a →
        (Q x y ↔ a = o)
```

### [pure_contact](ReturnPureAction.lean#L107)

Theorem · The exact action and its two readings, A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {A : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        rf_rule
            Q A →
          (Q x y ↔
            rf_silent_image
              Q (A x y))
```

### [pure_exact](ReturnPureAction.lean#L129)

Theorem · The exact action and its two readings, A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    rf_exact
      Q
      (State.Deflect
        Q e)
```

### [pure_flip](ReturnPureAction.lean#L134)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (rf_other
          Q A)
        (po_other
          Q)
```

### [pure_act_pull](ReturnPureAction.lean#L149)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        rf_rule
            Q A →
          ∀ (x y : X),
            ev_pull
              Q
              (rf_action
                Q A x y)
```

### [pure_act_cube](ReturnPureAction.lean#L173)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c x y : X} {A : X → X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        rf_rule
            Q A →
          pure_act_form
              Q e x y a →
            Concise.NativeIncidencePlane.Times Q e f a a b →
              Concise.NativeIncidencePlane.Times Q e f a b c →
                rf_value
                  Q A e x y c
```

### [pure_act_value](ReturnPureAction.lean#L192)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x y : X),
      Concise.NativeIncidenceDiagram.AxisValue Q e
        (rf_value
          Q
          (State.Deflect
            Q e)
          e x y)
```

### [pure_act_formula](ReturnPureAction.lean#L203)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    (rf_value
        Q
        (State.Deflect
          Q e)
        e x y z ↔
      ∃ t a b,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y t ∧
          Concise.NativeIncidencePlane.Plus Q e f e t a ∧
            Concise.NativeIncidencePlane.Times Q e f a a b ∧ Concise.NativeIncidencePlane.Times Q e f a b z)
```

### [pure_act_pair](ReturnPureAction.lean#L221)

Theorem · The exact action and its two readings, Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v a
```

### [pure_act_value_rows](ReturnPureAction.lean#L226)

Theorem · The exact action and its two readings, Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
        (rf_value
            Q
            (State.Deflect
              Q e)
            e x y z ↔
          rf_value
            Q
            (State.Deflect
              Q e)
            e u v z)
```

## ReturnPureAxis

### [pure_axis_scale](ReturnPureAxis.lean#L50)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X},
  State.Start
      Q e f o →
    State.RightScale
        Q e f a x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y
```

### [pure_axis_carry](ReturnPureAxis.lean#L57)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k y
```

### [pure_axis_line](ReturnPureAxis.lean#L66)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X},
  State.Start
      Q e f o →
    State.Covers
        (State.RightScale
          Q e f a) →
      State.LineMotion
        Q
        (State.RightScale
          Q e f a)
```

### [pure_axis_pair](ReturnPureAxis.lean#L77)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Radial Q e a →
      ¬Concise.NativeIncidencePlane.Origin Q a →
        ∃ b,
          sc_pair
            Q
            (State.RightScale
              Q e f a)
            (State.RightScale
              Q e f b)
```

### [pure_axis](ReturnPureAxis.lean#L85)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    pj_axis
      Q e o
```

### [pure_axis_outside](ReturnPureAxis.lean#L94)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
```

### [pure_axis_reflect](ReturnPureAxis.lean#L99)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop},
  State.Start
      Q e f o →
    pmv_pair
        Q M N →
      sc_pair
        Q M N
```

### [pure_sgl_axis](ReturnPureAxis.lean#L105)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      sgl_axis
        Q e o
```

### [pure_axis_iff](ReturnPureAxis.lean#L128)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    (sgl_axis
        Q e o ↔
      cor_roots
        Q e f)
```

### [pure_step_hit](ReturnPureAxis.lean#L141)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k x : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x k a →
      ¬Concise.NativeIncidencePlane.Origin Q a → ∃ t, Concise.NativeIncidencePlane.Radial Q k t ∧ Q x t
```

### [pure_test](ReturnPureAxis.lean#L152)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x : X),
      (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q x t) ∨
        sx_quiet
          Q e x
```

### [pure_step_opposite](ReturnPureAxis.lean#L162)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e a o →
      ent_same
        Q e e a a
```

### [pure_step](ReturnPureAxis.lean#L192)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    sgl_step
      Q e f (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e)
```

## ReturnPureBack

### [pure_back_axis](ReturnPureBack.lean#L41)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
  {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G e E →
      G o O →
        State.DistinctAxis
            R E →
          sgl_frame
              Q e o M →
            sgl_axis
              R E O
```

### [pure_back_step](ReturnPureBack.lean#L59)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
  {E F : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G e E →
      G f F →
        (∀ (A B : Y → Y → Prop),
            pmv_pair
                R A B →
              sc_pair
                R A B) →
          sgl_step
              Q e f M →
            State.DistinctAxis
                R E →
              sgl_step
                R E F
                (ir_push
                  G M)
```

### [pure_back_transport](ReturnPureBack.lean#L75)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
  {E O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G →
    G e E →
      G o O →
        State.DistinctAxis
            R E →
          sgl_frame
              Q e o M →
            Concise.ContactInput.datum Q →
              ∃ N,
                sgl_frame
                    R E O N ∧
                  ∀ (D : Y → Y → Prop),
                    pmv_pair
                        R D D →
                      sgl_row
                        R E D
```

### [pure_back_frames](ReturnPureBack.lean#L107)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M ↔
    cf_frame
      Q e o M
```

### [pure_back_criterion](ReturnPureBack.lean#L110)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    cf_datum
      Q
```

### [pure_back_flip](ReturnPureBack.lean#L116)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    sgl_frame
        Q e o M →
      Concise.ContactInput.datum Q →
        sgl_frame
            (po_flip
              Q o)
            e o
            (State.Chain
              (po_neg
                Q o)
              M) ∧
          Concise.ContactInput.datum
            (po_flip
              Q o)
```

### [pure_back](ReturnPureBack.lean#L132)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∃ o M,
      sgl_frame
          Q e o M ∧
        ∀ (D : X → X → Prop),
          pmv_pair
              Q D D →
            sgl_row
              Q e D
```

### [pure_pointed_iff](ReturnPureBack.lean#L148)

Theorem · Equivalence at the same marked unit

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ o M,
      sgl_frame
          Q e o M ∧
        ∀ (D : X → X → Prop),
          pmv_pair
              Q D D →
            sgl_row
              Q e D) ↔
    ∃ K L,
      rf_solution
        Q e K L
```

### [pure_iff](ReturnPureBack.lean#L159)

Theorem · Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    ∃ e K L,
      rf_solution
        Q e K L
```

### [pure_self_iff](ReturnPureBack.lean#L166)

Theorem · Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    ∃ e K L,
      rf_solution
          Q e K L ∧
        ∀ (R : Prop),
          pure_chain
              K L (Concise.ContactInput.datum Q) R →
            R
```

### [pure_read_both](ReturnPureBack.lean#L173)

Theorem · Logical strength of a recording

```lean
∀ {X : Type} {K L : X → X → X → Prop} {P : Prop},
  pure_record
      K
      (pure_record
        L P) →
    P
```

### [pure_strength](ReturnPureBack.lean#L178)

Theorem · Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {P : Prop},
  (∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L P)) ↔
    Concise.ContactInput.datum Q ∧ P
```

## ReturnPureCarry

### [pure_carry_axis](ReturnPureCarry.lean#L45)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop}
  {x' : Y},
  State.Start
      Q e f o →
    rf_law
        Q e o →
      State.Start
          R E F O →
        rf_law
            R E O →
          cor_plane_axes
              Q e f o R E F O W →
            gp_grid
                Q e f R E F W x x' →
              Concise.NativeIncidencePlane.Radial Q e x → W x x'
```

### [pure_carry_difference](ReturnPureCarry.lean#L60)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o a →
      Concise.NativeIncidencePlane.Plus Q e f a b e →
        idc_core
          Q e f o b
```

### [pure_carry_step](ReturnPureCarry.lean#L76)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop}
  {x' y' z' : Y},
  State.Start
      Q e f o →
    rf_law
        Q e o →
      State.Start
          R E F O →
        rf_law
            R E O →
          cor_plane_axes
              Q e f o R E F O W →
            gp_grid
                Q e f R E F W x x' →
              gp_grid
                  Q e f R E F W y y' →
                gp_grid
                    Q e f R E F W z z' →
                  (rf_value
                        Q
                        (State.Deflect
                          Q e)
                        e x y z →
                      rf_value
                        R
                        (State.Deflect
                          R E)
                        E x' y' z') ∧
                    (rf_partner
                        Q
                        (State.Deflect
                          Q e)
                        e x y z →
                      rf_partner
                        R
                        (State.Deflect
                          R E)
                        E x' y' z')
```

### [pure_carry](ReturnPureCarry.lean#L121)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  State.Start
      Q e f o →
    rf_law
        Q e o →
      State.Start
          R E F O →
        rf_law
            R E O →
          cor_plane_axes
              Q e f o R E F O W →
            ir_carry
                (gp_grid
                  Q e f R E F W)
                (rf_value
                  Q
                  (State.Deflect
                    Q e)
                  e)
                (rf_value
                  R
                  (State.Deflect
                    R E)
                  E) ∧
              ir_carry
                (gp_grid
                  Q e f R E F W)
                (rf_partner
                  Q
                  (State.Deflect
                    Q e)
                  e)
                (rf_partner
                  R
                  (State.Deflect
                    R E)
                  E)
```

## ReturnPureClosure

### [pure_corner](ReturnPureClosure.lean#L55)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Corner
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α →
        Concise.NativeIncidencePlane.Corner Q e f α.val
```

### [pure_grid](ReturnPureClosure.lean#L62)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Grid
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ →
        Concise.NativeIncidencePlane.Grid Q e f α.val β.val γ.val
```

### [pure_plus](ReturnPureClosure.lean#L73)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Plus
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Plus Q e f α.val β.val γ.val
```

### [pure_times](ReturnPureClosure.lean#L91)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Times
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Times Q e f α.val β.val γ.val
```

### [pure_start](ReturnPureClosure.lean#L106)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      State.Start
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
```

### [pure_grid_iff](ReturnPureClosure.lean#L119)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Grid
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Grid Q e f α.val β.val γ.val
```

### [pure_star](ReturnPureClosure.lean#L129)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f α.val β.val
```

### [pure_comparison](ReturnPureClosure.lean#L147)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      gp_axis
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        Q e f
        (ix_axis
          Q e f o)
```

### [pure_again](ReturnPureClosure.lean#L163)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o)
      (x :
        Subtype
          (idc_core
            Q e f o)),
      idc_core
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
        x
```

### [pure_core_roots](ReturnPureClosure.lean#L184)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      cor_roots
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
```

### [pure_core_law](ReturnPureClosure.lean#L190)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      rf_law
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨o,
          ix_origin
            s⟩
```

### [pure_core_datum](ReturnPureClosure.lean#L194)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.ContactInput.datum
        (idc_rel
          Q
          (idc_core
            Q e f o))
```

### [pure_return](ReturnPureClosure.lean#L201)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ Y R E F O s,
      cor_chart
          Q R E F O ∧
        Concise.ContactInput.datum R ∧
          rf_law
              R E O ∧
            Concise.ContactInput.datum
                (idc_rel
                  R
                  (idc_core
                    R E F O)) ∧
              rf_law
                  (idc_rel
                    R
                    (idc_core
                      R E F O))
                  ⟨E,
                    idc_unit
                      R E F O⟩
                  ⟨O,
                    ix_origin
                      s⟩ ∧
                gp_axis
                    (idc_rel
                      R
                      (idc_core
                        R E F O))
                    ⟨E,
                      idc_unit
                        R E F O⟩
                    ⟨F,
                      ix_upright
                        s⟩
                    R E F
                    (ix_axis
                      R E F O) ∧
                  ∀
                    (x :
                      Subtype
                        (idc_core
                          R E F O)),
                    idc_core
                      (idc_rel
                        R
                        (idc_core
                          R E F O))
                      ⟨E,
                        idc_unit
                          R E F O⟩
                      ⟨F,
                        ix_upright
                          s⟩
                      ⟨O,
                        ix_origin
                          s⟩
                      x
```

## ReturnPureLaw

### [pure_frame](ReturnPureLaw.lean#L52)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    (cor_roots
        Q e f ↔
      sgl_frame
        Q e o (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e))
```

### [pure_datum](ReturnPureLaw.lean#L63)

Theorem · The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      Concise.ContactInput.datum Q
```

### [pure_shift](ReturnPureLaw.lean#L68)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    sc_shift
      Q e o
```

### [pure_base](ReturnPureLaw.lean#L78)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      sc_base
        Q e o
```

### [pure_law](ReturnPureLaw.lean#L87)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      rf_law
        Q e o
```

### [pure_law_iff](ReturnPureLaw.lean#L94)

Theorem · Frame and return law on a source

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    (rf_law
        Q e o ↔
      cor_roots
        Q e f)
```

## ReturnPureLift

### [pure_lift_neg](ReturnPureLift.lean#L42)

Theorem · A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q
        (po_neg
          Q o)
        (po_neg
          Q o) →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q
            (po_neg
              Q o))
          e o N →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
          (po_flip
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q
              (po_neg
                Q o))
            o)
```

### [pure_lift_chart](ReturnPureLift.lean#L56)

Theorem · A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ent_datum
        Q →
      ∃ Y R G E F O,
        State.Start
            R E F O ∧
          cor_roots
              R E F ∧
            State.DistinctAxis
                Q e ∧
              G e E ∧
                G o O ∧
                  (∀ {x : X} {a b : Y}, G x a → G x b → a = b) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∨
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                        (po_flip
                          R O)
                        G)
```

### [pure_lift_table](ReturnPureLift.lean#L80)

Theorem · A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X Y : Type} {G : X → Y → Prop},
  (∀ {x : X} {a b : Y}, G x a → G x b → a = b) →
    ∀ (C : Y → Y → Y → Prop),
      ∃ K,
        ir_carry
          G K C
```

### [pure_lift_cycle](ReturnPureLift.lean#L90)

Theorem · A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {Y : Type} {R : Y → Y → Prop} {E F O : Y} {A : Y → Y → Y → Y → Prop},
  State.Start
      R E F O →
    rf_exact
        R A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (po_flip
          R O)
        (rf_other
          R A)
```

## ReturnPureMotion

### [pure_change](ReturnPureMotion.lean#L51)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u u e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e v v e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e)
            (State.ReadAxes
              Q e f u v)
```

### [pure_quiet](ReturnPureMotion.lean#L79)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    sx_quiet
      Q e f
```

### [pure_reflect](ReturnPureMotion.lean#L83)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    pj_axis
        Q e o →
      pmv_pair
          Q M N →
        sc_pair
          Q M N
```

### [pure_row_of_turn](ReturnPureMotion.lean#L89)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    pj_axis
        Q e o →
      sc_turn
          Q D →
        sgl_row
          Q e D
```

### [pure_simultaneous](ReturnPureMotion.lean#L104)

Theorem · The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop},
  State.Start
      Q e f o →
    sc_pair
        Q D D →
      sc_turn
        Q D
```

### [pure_exchange](ReturnPureMotion.lean#L119)

Theorem · Frame and return law on a source, The generated chart repeats the input, Equivalence at the same marked unit, Logical strength of a recording

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    pj_axis
        Q e o →
      ∃ D,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D f e ∧
            sgl_row
              Q e D
```

### [pure_normalize](ReturnPureMotion.lean#L125)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      ¬Concise.NativeIncidencePlane.Origin Q x →
        ∃ y t,
          (idc_core
                Q e f o x →
              idc_core
                Q e f o y) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y e ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e t x y ∧
                ¬Concise.NativeIncidencePlane.Origin Q t
```

### [pure_mate](ReturnPureMotion.lean#L145)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x e →
      ∃ y,
        (idc_core
              Q e f o x →
            idc_core
              Q e f o y) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y e ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y o
```

### [pure_transport](ReturnPureMotion.lean#L176)

Theorem · Frame and return law on a source, A solution on the original names, The generated chart repeats the input, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      ∀ (x : X),
        ∃ D y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e) D ∧
            D x y ∧
              Concise.NativeIncidencePlane.Radial Q e y ∧
                (idc_core
                    Q e f o x →
                  ∀ {a b : X},
                    D a b →
                      (idc_core
                          Q e f o a ↔
                        idc_core
                          Q e f o b))
```

### [pure_move](ReturnPureMotion.lean#L197)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      idc_core
          Q e f o x →
        ∃ D y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧
              Concise.NativeIncidencePlane.Radial Q e y ∧
                ∀ {a b : X},
                  D a b →
                    (idc_core
                        Q e f o a ↔
                      idc_core
                        Q e f o b)
```

## ReturnPureNames

### [pure_names](ReturnPureNames.lean#L57)

Theorem · Both readings on the names of two inputs

```lean
∀ {X : Type} {K : X → X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type} {E : Y}
  {C D' : Y → Y → Y → Prop} {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z} {Z' : Type} {S : Z' → Z' → Prop}
  {E' F' O' : Z'} {D₁ : X → Z → Prop} {D₂ : Y → Z' → Prop},
  State.Start
      P i' j' o' →
    cor_roots
        P i' j' →
      State.Start
          S E' F' O' →
        cor_roots
            S E' F' →
          (∀ (x : Z), ∃ y, D₁ y x) →
            (∀ (y : Z'), ∃ x, D₂ x y) →
              (∀ {x : X} {a b : Z}, D₁ x a → D₁ x b → a = b) →
                (∀ {x : Y} {a b : Z'}, D₂ x a → D₂ x b → a = b) →
                  D₁ e i' →
                    D₂ E E' →
                      ir_carry
                          D₁ K
                          (rf_value
                            P
                            (State.Deflect
                              P i')
                            i') →
                        ir_carry
                            D₁ L
                            (rf_partner
                              P
                              (State.Deflect
                                P i')
                              i') →
                          ir_carry
                              D₂ C
                              (rf_value
                                S
                                (State.Deflect
                                  S E')
                                E') →
                            ir_carry
                                D₂ D'
                                (rf_partner
                                  S
                                  (State.Deflect
                                    S E')
                                  E') →
                              have U :=
                                idc_pull
                                  P i' j' o' D₁;
                              have V :=
                                idc_pull
                                  S E' F' O' D₂;
                              have ok := fun B =>
                                B e E ∧
                                  (∀ (x : X), U x ↔ ∃ y, B x y) ∧
                                    (∀ (y : Y), V y ↔ ∃ x, B x y) ∧
                                      ir_carry
                                          B K C ∧
                                        ir_carry
                                          B L D';
                              ∃ B H, ok B ∧ ok H ∧ ∃ x y, B x y ∧ ¬H x y
```

### [pure_common](ReturnPureNames.lean#L114)

Theorem · Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum R →
      ∃ e K L E C D U V,
        rf_solution
            Q e K L ∧
          rf_solution
              R E C D ∧
            have ok := fun B =>
              B e E ∧
                (∀ (x : X), U x ↔ ∃ y, B x y) ∧
                  (∀ (y : Y), V y ↔ ∃ x, B x y) ∧
                    ir_carry
                        B K C ∧
                      ir_carry
                        B L D;
            ∃ B H, ok B ∧ ok H ∧ ∃ x y, B x y ∧ ¬H x y
```

## ReturnPurePair

### [pure_distinct](ReturnPurePair.lean#L52)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
      Concise.NativeIncidencePlane.Times Q e f x y e → Concise.NativeIncidencePlane.Plus Q e f x y o → x ≠ y
```

### [pure_phases](ReturnPurePair.lean#L65)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      ∃ j,
        i ≠ j ∧
          Concise.NativeIncidencePlane.Plus Q e f i j o ∧
            State.AxialPhase
                Q e f o j ∧
              ∀ (k : X),
                State.AxialPhase
                    Q e f o k →
                  k = i ∨ k = j
```

### [pure_axes](ReturnPurePair.lean#L75)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          ge_match
              Q e f o R E F O T →
            ∃ A B,
              cor_plane_axes
                  Q e f o R E F O A ∧
                cor_plane_axes
                    Q e f o R E F O B ∧
                  (∀ {x : X} {y : Y}, T x y → A x y ∧ B x y) ∧
                    (∃ i I J,
                        State.AxialPhase
                            Q e f o i ∧
                          State.AxialPhase
                              R E F O I ∧
                            State.AxialPhase
                                R E F O J ∧
                              I ≠ J ∧
                                Concise.NativeIncidencePlane.Plus R E F I J O ∧
                                  A i I ∧
                                    B i J ∧
                                      gp_grid
                                          Q e f R E F A i I ∧
                                        gp_grid
                                            Q e f R E F B i J ∧
                                          ¬gp_grid
                                              Q e f R E F B i I) ∧
                      ∀ (W : X → Y → Prop),
                        cor_plane_axes
                            Q e f o R E F O W →
                          (∀ (x : X) (y : Y), W x y ↔ A x y) ∨ ∀ (x : X) (y : Y), W x y ↔ B x y
```

### [pure_pair](ReturnPurePair.lean#L107)

Theorem · Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  State.Start
      Q e f o →
    cor_roots
        Q e f →
      State.Start
          R E F O →
        cor_roots
            R E F →
          have A :=
            idc_core
              Q e f o;
          have B :=
            idc_core
              R E F O;
          have plane := fun D x y =>
            gp_grid
              Q e f R E F D x.val y.val;
          ∃ U V,
            cor_plane_axes
                Q e f o R E F O U ∧
              cor_plane_axes
                  Q e f o R E F O V ∧
                (∀ {x : X} {y : Y},
                    cor_graph
                        Q e f o R E F O x y →
                      U x y ∧ V x y) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (idc_rel
                        Q A)
                      (idc_rel
                        R B)
                      (plane U) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                        (idc_rel
                          Q A)
                        (idc_rel
                          R B)
                        (plane V) ∧
                      (∃ i I J,
                          State.AxialPhase
                              Q e f o i.val ∧
                            State.AxialPhase
                                R E F O I.val ∧
                              State.AxialPhase
                                  R E F O J.val ∧
                                I ≠ J ∧
                                  Concise.NativeIncidencePlane.Plus R E F I.val J.val O ∧
                                    plane U i I ∧ plane V i J ∧ ¬plane V i I) ∧
                        ∀ (W : X → Y → Prop),
                          cor_plane_axes
                              Q e f o R E F O W →
                            (∀ (x : Subtype A) (y : Subtype B), plane W x y ↔ plane U x y) ∨
                              ∀ (x : Subtype A) (y : Subtype B), plane W x y ↔ plane V x y
```

## ReturnPurePartner

### [pure_act_reciprocal](ReturnPurePartner.lean#L50)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e c →
      Concise.NativeIncidenceDiagram.AxisValue Q e (Concise.NativeIncidencePlane.Reciprocal Q e f c)
```

### [pure_act_inverse](ReturnPurePartner.lean#L63)

Theorem · The exact action and its two readings, A solution on the original names, Two orientations on the generated part, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c x y z : X},
  State.Start
      Q e f o →
    rf_value
        Q
        (State.Deflect
          Q e)
        e x y c →
      (rf_inverse
          Q
          (rf_action
            Q
            (State.Deflect
              Q e)
            x y)
          e z ↔
        Concise.NativeIncidencePlane.Reciprocal Q e f c z)
```

### [pure_act_partner_iff](ReturnPurePartner.lean#L72)

Theorem · The exact action and its two readings, Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o c x y z t : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o →
      rf_value
          Q
          (State.Deflect
            Q e)
          e t y c →
        (rf_partner
            Q
            (State.Deflect
              Q e)
            e x y z ↔
          Concise.NativeIncidencePlane.Reciprocal Q e f c z)
```

### [pure_act_partner](ReturnPurePartner.lean#L87)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x y : X),
      Concise.NativeIncidenceDiagram.AxisValue Q e
        (rf_partner
          Q
          (State.Deflect
            Q e)
          e x y)
```

### [pure_act_negative](ReturnPurePartner.lean#L97)

Theorem · The exact action and its two readings, Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y w v t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x t o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e t y w →
          (Concise.NativeIncidencePlane.Plus Q e f e w a ↔ Concise.NativeIncidencePlane.Plus Q e f v a e)
```

### [pure_act_partner_formula](ReturnPurePartner.lean#L113)

Theorem · The exact action and its two readings, Two orientations on the generated part, Both readings on the names of two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    (rf_partner
        Q
        (State.Deflect
          Q e)
        e x y z ↔
      ∃ v a b c,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y v ∧
          Concise.NativeIncidencePlane.Plus Q e f v a e ∧
            Concise.NativeIncidencePlane.Times Q e f a a b ∧
              Concise.NativeIncidencePlane.Times Q e f a b c ∧
                Concise.NativeIncidencePlane.Reciprocal Q e f c z)
```

### [pure_act_partner_rows](ReturnPurePartner.lean#L132)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
        (rf_partner
            Q
            (State.Deflect
              Q e)
            e x y z ↔
          rf_partner
            Q
            (State.Deflect
              Q e)
            e u v z)
```

### [pure_act_agrees](ReturnPurePartner.lean#L144)

Theorem · The exact action and its two readings, A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
          (rf_value
            Q A e)
          (rf_value
            Q
            (State.Deflect
              Q e)
            e) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
          (rf_partner
            Q A e)
          (rf_partner
            Q
            (State.Deflect
              Q e)
            e)
```

## ReturnPureRecords

### [pure_record_same](ReturnPureRecords.lean#L39)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x z : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (w : X), ∃ u, M w u) →
      (∀ {w u : X}, M w u → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q w u) →
        (rf_reproduce
            Q M x z ↔
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x)
```

### [pure_record_blank](ReturnPureRecords.lean#L52)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x z : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    (∀ (w : X), ∃ u, M w u) →
      rf_silent_image
          Q M →
        rf_reproduce
            Q M x z →
          Concise.NativeIncidencePlane.Origin Q z
```

### [pure_record_pull](ReturnPureRecords.lean#L65)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      ∀ (x y : X),
        ev_pull
          Q
          (rf_action
            Q A x y)
```

### [pure_record_neutral](ReturnPureRecords.lean#L92)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Concise.NativeIncidencePlane.Origin Q x ∨ Concise.NativeIncidencePlane.Origin Q y →
        ∀ {w u : X},
          rf_action
              Q A x y w u →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q w u
```

### [pure_record_zero](ReturnPureRecords.lean#L110)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Concise.NativeIncidencePlane.Origin Q x ∨ Concise.NativeIncidencePlane.Origin Q y →
        (rf_value
              Q A e x y z ↔
            z = e) ∧
          (rf_partner
              Q A e x y z ↔
            z = e)
```

### [pure_record_cut](ReturnPureRecords.lean#L138)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      Q x y →
        ¬rf_value
            Q A e x y e
```

### [pure_record_live](ReturnPureRecords.lean#L149)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      (∃ y,
          ¬rf_value
              Q A e e y e) ∧
        ∃ y,
          ¬rf_partner
              Q A e e y e
```

### [pure_record_total](ReturnPureRecords.lean#L163)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X → X → X → X → Prop},
  State.Start
      Q e f o →
    rf_exact
        Q A →
      ∀ (x y : X),
        (∃ z,
            rf_value
              Q A e x y z) ∧
          ∃ z,
            rf_partner
              Q A e x y z
```

### [pure_record_ready](ReturnPureRecords.lean#L186)

Def · Logical strength of a recording, Arbitrary sequences of recordings

```lean
{X : Type} → (X → X → X → Prop) → X → Prop
```

### [pure_record_carry](ReturnPureRecords.lean#L189)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {e : X} {Y : Type} {G : X → Y → Prop} {E O : Y} {J : Y → Y → Y → Prop},
  (∀ (x : X), ∃ u, G x u) →
    (∀ (u : Y), ∃ x, G x u) →
      G e E →
        ir_carry
            G K J →
          (∀ (y z : Y), (J O y z ↔ z = E) ∧ (J y O z ↔ z = E)) →
            (∃ y, ¬J E y E) →
              (∃ z, J E E z) →
                pure_record_ready
                  K e
```

### [pure_record_tables](ReturnPureRecords.lean#L219)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    pure_record_ready
        K e ∧
      pure_record_ready
        L e
```

### [pure_record](ReturnPureRecords.lean#L236)

Def · Logical strength of a recording, Arbitrary sequences of recordings

```lean
{X : Type} → (X → X → X → Prop) → Prop → Prop
```

### [pure_chain](ReturnPureRecords.lean#L243)

Def · Logical strength of a recording, Arbitrary sequences of recordings

```lean
{X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop → Prop → Prop
```

### [pure_chain_start](ReturnPureRecords.lean#L250)

Theorem · Logical strength of a recording

```lean
∀ {X : Type} (K L : X → X → X → Prop) (P : Prop),
  pure_chain
    K L P P
```

### [pure_chain_next](ReturnPureRecords.lean#L253)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K L : X → X → X → Prop} {P R : Prop},
  pure_chain
      K L P R →
    pure_chain
        K L P
        (pure_record
          K R) ∧
      pure_chain
        K L P
        (pure_record
          L R)
```

### [pure_chain_append](ReturnPureRecords.lean#L257)

Theorem · Supporting result

```lean
∀ {X : Type} {K L : X → X → X → Prop} {P R T : Prop},
  pure_chain
      K L P R →
    pure_chain
        K L R T →
      pure_chain
        K L P T
```

### [pure_record_read](ReturnPureRecords.lean#L262)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {P : Prop},
  pure_record
      K P →
    P
```

### [pure_chain_read](ReturnPureRecords.lean#L267)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K L : X → X → X → Prop} {P R : Prop},
  pure_chain
      K L P R →
    R → P
```

### [pure_record_write](ReturnPureRecords.lean#L274)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {e : X} {P : Prop},
  pure_record_ready
      K e →
    P →
      pure_record
        K P
```

### [pure_chain_iff](ReturnPureRecords.lean#L285)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {P R : Prop},
  rf_solution
      Q e K L →
    pure_chain
        K L P R →
      (R ↔ P)
```

### [pure_register](ReturnPureRecords.lean#L290)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ (P : Prop),
  P →
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rf_solution
          G E U V →
        ∀ (T : Prop),
          pure_chain
              U V P T →
            T
```

### [pure_chain_extend](ReturnPureRecords.lean#L296)

Theorem · Supporting result

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {P R : Prop},
  rf_solution
      Q e K L →
    pure_chain
        K L P R →
      (R ↔ P) ∧
        (pure_chain
              K L P
              (pure_record
                K R) ∧
            (pure_record
                K R ↔
              P)) ∧
          pure_chain
              K L P
              (pure_record
                L R) ∧
            (pure_record
                L R ↔
              P)
```

### [pure_chain_return](ReturnPureRecords.lean#L304)

Theorem · Arbitrary sequences of recordings

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∀ (T : Prop),
      pure_chain
          K L
          (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
            rf_solution
                G E U V →
              ∀ (P R : Prop),
                pure_chain
                    U V P R →
                  (R ↔ P))
          T →
        T
```

## ReturnPureRestriction

### [pure_homogeneous](ReturnPureRestriction.lean#L54)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Homogeneous
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
```

### [pure_radial](ReturnPureRestriction.lean#L64)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (Concise.NativeIncidencePlane.Radial
          (idc_rel
            Q
            (idc_core
              Q e f o))
          α β ↔
        Concise.NativeIncidencePlane.Radial Q α.val β.val)
```

### [pure_same](ReturnPureRestriction.lean#L79)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ¬Concise.NativeIncidencePlane.Origin Q α.val →
        (Concise.NativeIncidencePlane.Same
            (idc_rel
              Q
              (idc_core
                Q e f o))
            α β γ ↔
          Concise.NativeIncidencePlane.Same Q α.val β.val γ.val)
```

### [pure_rows](ReturnPureRestriction.lean#L86)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (idc_rel
            Q
            (idc_core
              Q e f o))
          α β ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q α.val β.val)
```

### [pure_core_exchange](ReturnPureRestriction.lean#L93)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ExchangeAxes
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
```

### [pure_parallel](ReturnPureRestriction.lean#L113)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        (∀ {x y : X},
            M x y →
              (idc_core
                  Q e f o x ↔
                idc_core
                  Q e f o y)) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel
            (idc_rel
              Q
              (idc_core
                Q e f o))
            (ix_acts
              (idc_core
                Q e f o)
              M)
```

### [pure_slide](ReturnPureRestriction.lean#L127)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      ∃ M,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide
            (idc_rel
              Q
              (idc_core
                Q e f o))
            ⟨f,
              ix_upright
                s⟩
            M ∧
          M
            ⟨o,
              ix_origin
                s⟩
            ⟨e,
              idc_unit
                Q e f o⟩
```

### [pure_no_common](ReturnPureRestriction.lean#L139)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (¬State.CommonNeighbor
            (idc_rel
              Q
              (idc_core
                Q e f o))
            α β ↔
        ¬State.CommonNeighbor
            Q α.val β.val)
```

### [pure_spine](ReturnPureRestriction.lean#L150)

Theorem · The generated chart repeats the input

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
```

## ReturnPureSolution

### [pure_marked](ReturnPureSolution.lean#L54)

Theorem · A solution on the original names, Both readings on the names of two inputs, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      ∃ K L Y R G E F O,
        rf_solution
            Q e K L ∧
          State.Start
              R E F O ∧
            cor_roots
                R E F ∧
              G e E ∧
                G o O ∧
                  (∀ {x : X} {a b : Y}, G x a → G x b → a = b) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∨
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                          (po_flip
                            R O)
                          G) ∧
                      rf_exact
                          R
                          (State.Deflect
                            R E) ∧
                        ∀ (A : Y → Y → Y → Y → Prop),
                          rf_exact
                              R A →
                            ir_carry
                                G K
                                (rf_value
                                  R A E) ∧
                              ir_carry
                                G L
                                (rf_partner
                                  R A E)
```

### [pure_solution](ReturnPureSolution.lean#L75)

Theorem · A solution on the original names, Equivalence at the same marked unit, Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e K L,
      rf_solution
        Q e K L
```

### [pure_internal](ReturnPureSolution.lean#L82)

Theorem · Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e K L,
      rf_solution
          Q e K L ∧
        ∀ (P R : Prop),
          pure_chain
              K L P R →
            (R ↔ P) ∧
              pure_chain
                  K L P
                  (pure_record
                    K R) ∧
                pure_chain
                  K L P
                  (pure_record
                    L R)
```

### [pure_self](ReturnPureSolution.lean#L91)

Theorem · Logical strength of a recording, Arbitrary sequences of recordings

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e K L,
      rf_solution
          Q e K L ∧
        ∀ (R : Prop),
          pure_chain
              K L (Concise.ContactInput.datum Q) R →
            R
```

