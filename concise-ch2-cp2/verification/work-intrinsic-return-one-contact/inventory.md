# Local declarations

The 193 named theorems and 28 other declarations in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnCentralCell

### [zcn_cycle](ReturnCentralCell.lean#L37)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ¬ent_same
          Q x y y x →
      (uc_process
          Q e o M ↔
        ∀ (A B : X → X → Prop),
          sc_pair
              Q A B →
            ∀ (u v w z : X),
              A x u →
                A y v →
                  B w x →
                    B z y →
                      ent_same
                        Q u v w z)
```

### [zcn_cell](ReturnCentralCell.lean#L68)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (ent_datum
          Q ↔
        ∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            ∀ (u v w z : X),
              A x u →
                A y v →
                  B w x →
                    B z y →
                      ent_same
                        Q u v w z)
```

### [zcn_return](ReturnCentralCell.lean#L85)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    ∃ e o M t,
      ent_frame
          Q e o M ∧
        ¬ent_same
              Q e t t e ∧
          ∀ (A B : X → X → Prop),
            pmv_pair
                Q A B →
              ∀ (u v w z : X),
                A e u →
                  A t v →
                    B w e →
                      B z t →
                        ent_same
                          Q u v w z
```

### [zcn_positive](ReturnCentralCell.lean#L98)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (ent_datum
          Q ↔
        ∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            ∀ (u v w z : X),
              A x u →
                A y v →
                  B w x →
                    B z y →
                      ∀ (H J : X → X → Prop),
                        pmv_pair
                            Q H J →
                          State.Chain
                              H Q u v →
                            State.Chain
                              H Q w z)
```

### [zcn_full](ReturnCentralCell.lean#L113)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y u v : X} {M A B : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            ∀ (u v w z : X),
              A x u →
                A y v →
                  B w x →
                    B z y →
                      ∀ (H J : X → X → Prop),
                        pmv_pair
                            Q H J →
                          State.Chain
                              H Q u v →
                            State.Chain
                              H Q w z) →
        pmv_pair
            Q A B →
          A a u →
            B b v →
              ent_same
                Q a b u v
```

## ReturnCentralChart

### [zcn_value](ReturnCentralChart.lean#L39)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' u' v' t' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
          State.DistinctAxis
              Q e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              F x x' →
                F y y' →
                  F u u' →
                    F v v' →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                        (ent_same
                            Q x y u v ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E u' v' t')
```

### [zcn_rotate](ReturnCentralChart.lean#L60)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y u v t : X} {A B : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      sc_pair
          Q A B →
        A e a →
          A x u →
            B y v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y t →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v t ↔
                  State.CommutesAt
                    Q e f a t)
```

### [zcn_diagonal](ReturnCentralChart.lean#L83)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.SquareValue
        Q e f t →
      ∃ x,
        Concise.NativeIncidencePlane.Radial Q e x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x t
```

## ReturnCentralCross

### [zcn_expand](ReturnCentralCross.lean#L37)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d h i j k x y z u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f a b u →
      Concise.NativeIncidencePlane.Plus Q e f c d v →
        Concise.NativeIncidencePlane.Times Q e f u v z →
          Concise.NativeIncidencePlane.Times Q e f a c i →
            Concise.NativeIncidencePlane.Times Q e f b d j →
              Concise.NativeIncidencePlane.Times Q e f b c x →
                Concise.NativeIncidencePlane.Times Q e f a d y →
                  Concise.NativeIncidencePlane.Plus Q e f i j h →
                    Concise.NativeIncidencePlane.Plus Q e f x y k →
                      Concise.NativeIncidencePlane.Plus Q e f h k z
```

### [zcn_twice](ReturnCentralCross.lean#L49)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f x x o → x = o
```

### [zcn_cross](ReturnCentralCross.lean#L62)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o h i k l x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {a b r s z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
          Concise.NativeIncidencePlane.Times Q e f a i r →
            Concise.NativeIncidencePlane.Times Q e f b i s →
              Concise.NativeIncidencePlane.Times Q e f r b z →
                Concise.NativeIncidencePlane.Times Q e f s a z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f h h →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
          Concise.NativeIncidencePlane.Plus Q e f k l o →
            Concise.NativeIncidencePlane.Times Q e f h i x →
              Concise.NativeIncidencePlane.Times Q e f k i y →
                Concise.NativeIncidencePlane.Times Q e f y h z →
                  Concise.NativeIncidencePlane.Times Q e f x k z
```

## ReturnCentralDatum

### [zcn_equation](ReturnCentralDatum.lean#L38)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (ent_datum
          Q ↔
        (∀ (A : X → X → Prop),
            pmv_pair
                Q A A →
              ∀ (u v : X),
                A x u →
                  A y v →
                    ent_same
                      Q x y u v) ∧
          ∀ (A B : X → X → Prop),
            pmv_pair
                Q A B →
              ∀ (w u v : X),
                Concise.NativeIncidencePlane.Radial Q e w →
                  A w u →
                    B w v →
                      ent_same
                        Q u v v u)
```

### [zcn_datum](ReturnCentralDatum.lean#L65)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    ∃ e o M t,
      ent_frame
          Q e o M ∧
        ¬ent_same
              Q e t t e ∧
          (∀ (A : X → X → Prop),
              pmv_pair
                  Q A A →
                ∀ (u v : X),
                  A e u →
                    A t v →
                      ent_same
                        Q e t u v) ∧
            ∀ (A B : X → X → Prop),
              pmv_pair
                  Q A B →
                ∀ (w u v : X),
                  Concise.NativeIncidencePlane.Radial Q e w →
                    A w u →
                      B w v →
                        ent_same
                          Q u v v u
```

### [zcn_single](ReturnCentralDatum.lean#L81)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            ∀ (u v : X),
              A x u →
                B y v →
                  ent_same
                    Q x y u v) →
        (ent_datum
            Q ↔
          ∀ (A B : X → X → Prop),
            pmv_pair
                Q A B →
              ∀ (w u v : X),
                Concise.NativeIncidencePlane.Radial Q e w →
                  A w u →
                    B w v →
                      ent_same
                        Q u v v u)
```

## ReturnCentralImages

### [zcn_skew](ReturnCentralImages.lean#L37)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j k l x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      i ≠ j →
        (∀ {a b r s z : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              Concise.NativeIncidencePlane.Times Q e f a i r →
                Concise.NativeIncidencePlane.Times Q e f b i s →
                  Concise.NativeIncidencePlane.Times Q e f r b z →
                    Concise.NativeIncidencePlane.Times Q e f s a z) →
          (∀ {a b r s z : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
                Concise.NativeIncidencePlane.Times Q e f a j r →
                  Concise.NativeIncidencePlane.Times Q e f b j s →
                    Concise.NativeIncidencePlane.Times Q e f r b z →
                      Concise.NativeIncidencePlane.Times Q e f s a z) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
              Concise.NativeIncidencePlane.Plus Q e f x y o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
                  Concise.NativeIncidencePlane.Plus Q e f k l o →
                    State.CommutesAt
                      Q e f x k
```

### [zcn_images](ReturnCentralImages.lean#L61)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o z w u v : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' u' v' w' z' a' b' r' s' h' : Y} {L W : Y → Y → Prop},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
          State.DistinctAxis
              Q e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                F u u' →
                  F v v' →
                    F w w' →
                      F z z' →
                        sc_pair
                            R L W →
                          L E a' →
                            W b' E →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I
                                  a' b' →
                                L x' u' →
                                  L y' v' →
                                    W w' x' →
                                      W z' y' →
                                        Concise.NativeIncidencePlane.Times R E I a' t' r' →
                                          Concise.NativeIncidencePlane.Times R E I b' t' s' →
                                            Concise.NativeIncidencePlane.Times R E I r' b' h' →
                                              (ent_same
                                                  Q u v w z ↔
                                                Concise.NativeIncidencePlane.Times R E I s' a' h')
```

### [zcn_test](ReturnCentralImages.lean#L83)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  F x x' →
                    F y y' →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                        ((∀ (A B : X → X → Prop),
                            sc_pair
                                Q A B →
                              ∀ (u v w z : X),
                                A x u →
                                  A y v →
                                    B w x →
                                      B z y →
                                        ent_same
                                          Q u v w z) ↔
                          ∀ {a b r s h : Y},
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I a
                                b →
                              Concise.NativeIncidencePlane.Times R E I a t' r →
                                Concise.NativeIncidencePlane.Times R E I b t' s →
                                  Concise.NativeIncidencePlane.Times R E I r b h →
                                    Concise.NativeIncidencePlane.Times R E I s a h)
```

## ReturnCentralMarked

### [zcn_marked](ReturnCentralMarked.lean#L38)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ¬ent_same
          Q x y y x →
      (uc_process
          Q e o M ↔
        (∀ (A : X → X → Prop),
            sc_pair
                Q A A →
              ∀ (u v : X),
                A x u →
                  A y v →
                    ent_same
                        Q x y u v ∨
                      ent_same
                        Q y x u v) ∧
          ∀ (A B : X → X → Prop),
            sc_pair
                Q A B →
              ∀ (u v : X),
                A e u →
                  B v e →
                    ent_same
                      Q u u v v)
```

### [zcn_transfer](ReturnCentralMarked.lean#L65)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M N : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      sc_pair
          Q D D →
        uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
          (ent_datum
              Q ↔
            uc_process
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N)
```

### [zcn_minimal](ReturnCentralMarked.lean#L80)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (ent_datum
          Q ↔
        (∀ (A : X → X → Prop),
            pmv_pair
                Q A A →
              ∀ (u v : X),
                A x u →
                  A y v →
                    ent_same
                        Q x y u v ∨
                      ent_same
                        Q y x u v) ∧
          ∀ (A B : X → X → Prop),
            pmv_pair
                Q A B →
              ∀ (u v : X),
                A e u →
                  B v e →
                    ent_same
                      Q u u v v)
```

### [zcn_two](ReturnCentralMarked.lean#L106)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    ∃ e o M t,
      ent_frame
          Q e o M ∧
        ¬ent_same
              Q e t t e ∧
          (∀ (A : X → X → Prop),
              pmv_pair
                  Q A A →
                ∀ (u v : X),
                  A e u →
                    A t v →
                      ent_same
                          Q e t u v ∨
                        ent_same
                          Q t e u v) ∧
            ∀ (A B : X → X → Prop),
              pmv_pair
                  Q A B →
                ∀ (u v : X),
                  A e u →
                    B v e →
                      ent_same
                        Q u u v v
```

### [zcn_residual](ReturnCentralMarked.lean#L120)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            ∀ (u v : X),
              A x u →
                B y v →
                  ent_same
                    Q x y u v) →
        (ent_datum
            Q ↔
          ∀ (A B : X → X → Prop),
            pmv_pair
                Q A B →
              ∀ (u v : X),
                A e u →
                  B v e →
                    ent_same
                      Q u u v v)
```

## ReturnCentralNormal

### [zcn_mixed](ReturnCentralNormal.lean#L37)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {a b z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
          Concise.NativeIncidencePlane.Times Q e f a b z → Concise.NativeIncidencePlane.Times Q e f b a z) →
      State.MixedCommute
        Q e f o
```

### [zcn_ray](ReturnCentralNormal.lean#L56)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
      Concise.NativeIncidencePlane.Times Q e f a b t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a a t
```

### [zcn_normal](ReturnCentralNormal.lean#L66)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E I O : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  ((∀ (A B : X → X → Prop),
                      sc_pair
                          Q A B →
                        ∀ (u v : X),
                          A e u →
                            B v e →
                              ent_same
                                Q u u v v) ↔
                    ∀ {a b z : Y},
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I a b →
                        Concise.NativeIncidencePlane.Times R E I a b z →
                          Concise.NativeIncidencePlane.Times R E I b a z)
```

## ReturnCentralNorms

### [zcn_preserve](ReturnCentralNorms.lean#L38)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a h i l x y u v t : X} {A B : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      sc_pair
          Q A B →
        A e a →
          A x u →
            B y v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a l →
                Concise.NativeIncidencePlane.Times Q e f l a h →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y t →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v i →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i i →
                          State.CommutesAt
                            Q e f h t
```

### [zcn_norms](ReturnCentralNorms.lean#L64)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E I O : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  (∀ (A B : X → X → Prop),
                      sc_pair
                          Q A B →
                        ∀ (x u v : X),
                          Concise.NativeIncidencePlane.Radial Q e x →
                            A x u →
                              B x v →
                                ent_same
                                  Q u v v u) →
                    State.NormsCentral
                      R E I
```

### [zcn_join](ReturnCentralNorms.lean#L90)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ¬ent_same
          Q x y y x →
      (∀ (A : X → X → Prop),
          sc_pair
              Q A A →
            ∀ (u v : X),
              A x u →
                A y v →
                  ent_same
                    Q x y u v) →
        (∀ (A B : X → X → Prop),
            sc_pair
                Q A B →
              ∀ (w u v : X),
                Concise.NativeIncidencePlane.Radial Q e w →
                  A w u →
                    B w v →
                      ent_same
                        Q u v v u) →
          uc_process
            Q e o M
```

## ReturnCentralOne

### [zcn_fixed](ReturnCentralOne.lean#L40)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
          State.DistinctAxis
              Q e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              F x x' →
                F y y' →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                    (ent_same
                        Q x y y x ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I t' t')
```

### [zcn_read](ReturnCentralOne.lean#L53)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' a' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
          State.DistinctAxis
              Q e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                F x x' →
                  F y y' →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                      ∀ {L W : Y → Y → Prop},
                        sc_pair
                            R L W →
                          L E a' →
                            (∀ (u v : X),
                                ir_push
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse F) L x u →
                                  ir_push
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse F) W y v →
                                    ent_same
                                      Q x y u v) →
                              State.CommutesAt
                                R E I a' t'
```

### [zcn_one](ReturnCentralOne.lean#L70)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  F x x' →
                    F y y' →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                        ((∀ (A B : X → X → Prop),
                            sc_pair
                                Q A B →
                              ∀ (u v : X),
                                A x u →
                                  B y v →
                                    ent_same
                                      Q x y u v) ↔
                          State.ScalarCentre
                            R E I t')
```

### [zcn_units](ReturnCentralOne.lean#L96)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  F x x' →
                    F y y' →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                        State.NormsCentral
                            R E I →
                          (∀ (A : X → X → Prop),
                              sc_pair
                                  Q A A →
                                ∀ (u v : X),
                                  A x u →
                                    A y v →
                                      ent_same
                                        Q x y u v) →
                            State.ScalarCentre
                              R E I t'
```

## ReturnCentralOrientation

### [zcn_change](ReturnCentralOrientation.lean#L39)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i x y z u v t : X} {A B : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      sc_pair
          Q A B →
        A e a →
          A x u →
            B y v →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y t →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v i →
                  Concise.NativeIncidencePlane.Times Q e f a t z →
                    Concise.NativeIncidencePlane.Times Q e f i a z
```

### [zcn_unordered](ReturnCentralOrientation.lean#L55)

Theorem · Pair actions and a distinguished cell

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' y' t' s' : Y},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            State.DistinctAxis
                Q e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                  F x x' →
                    F y y' →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' t' →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E y' x' s' →
                          State.NormsCentral
                              R E I →
                            (∀ (A : X → X → Prop),
                                sc_pair
                                    Q A A →
                                  ∀ (u v : X),
                                    A x u →
                                      A y v →
                                        ent_same
                                            Q x y u v ∨
                                          ent_same
                                            Q y x u v) →
                              State.ScalarCentre
                                R E I t'
```

### [zcn_process](ReturnCentralOrientation.lean#L81)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ¬ent_same
          Q x y y x →
      (∀ (A : X → X → Prop),
          sc_pair
              Q A A →
            ∀ (u v : X),
              A x u →
                A y v →
                  ent_same
                      Q x y u v ∨
                    ent_same
                      Q y x u v) →
        (∀ (A B : X → X → Prop),
            sc_pair
                Q A B →
              ∀ (w u v : X),
                Concise.NativeIncidencePlane.Radial Q e w →
                  A w u →
                    B w v →
                      ent_same
                        Q u v v u) →
          uc_process
            Q e o M
```

## ReturnCentralProduct

### [zcn_subtract](ReturnCentralProduct.lean#L36)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b d i j x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f j d i →
      (∀ {a b r s z : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
            Concise.NativeIncidencePlane.Times Q e f a i r →
              Concise.NativeIncidencePlane.Times Q e f b i s →
                Concise.NativeIncidencePlane.Times Q e f r b z →
                  Concise.NativeIncidencePlane.Times Q e f s a z) →
        (∀ {a b r s z : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              Concise.NativeIncidencePlane.Times Q e f a j r →
                Concise.NativeIncidencePlane.Times Q e f b j s →
                  Concise.NativeIncidencePlane.Times Q e f r b z →
                    Concise.NativeIncidencePlane.Times Q e f s a z) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
            Concise.NativeIncidencePlane.Times Q e f a d x →
              Concise.NativeIncidencePlane.Times Q e f b d y →
                Concise.NativeIncidencePlane.Times Q e f x b z →
                  Concise.NativeIncidencePlane.Times Q e f y a z
```

### [zcn_part](ReturnCentralProduct.lean#L57)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      i ≠ j →
        ∃ d l,
          Concise.NativeIncidencePlane.Plus Q e f j d i ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f d l ∧
              Concise.NativeIncidencePlane.Plus Q e f d l o ∧ ¬Concise.NativeIncidencePlane.Origin Q d
```

### [zcn_fixed_product](ReturnCentralProduct.lean#L75)

Theorem · Pair actions and a distinguished cell, One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j k l y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {a b r s z : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
          Concise.NativeIncidencePlane.Times Q e f a i r →
            Concise.NativeIncidencePlane.Times Q e f b i s →
              Concise.NativeIncidencePlane.Times Q e f r b z →
                Concise.NativeIncidencePlane.Times Q e f s a z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
        Concise.NativeIncidencePlane.Plus Q e f i j o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
            Concise.NativeIncidencePlane.Plus Q e f k l o →
              Concise.NativeIncidencePlane.Times Q e f k i y →
                Concise.NativeIncidencePlane.Times Q e f i k y ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y y ∧
                    ∀ {h : X},
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f h h →
                        State.CommutesAt
                          Q e f h y
```

## ReturnContactLabActions

### [outside](ReturnContactLabActions.lean#L22)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ¬∀ (y : Concise.TransverseLab.Three.Pt F),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Three.Q
        Concise.TransverseLab.Three.pe y
```

### [upgrade](ReturnContactLabActions.lean#L26)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {A B : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop},
  pmv_pair
      Concise.TransverseLab.Three.Q A B →
    sc_pair
      Concise.TransverseLab.Three.Q A B
```

### [axis](ReturnContactLabActions.lean#L29)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (z : Concise.TransverseLab.Three.Pt F),
  Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe z →
    z = Concise.TransverseLab.Three.po ∨
      ∃ P R,
        sc_pair
            Concise.TransverseLab.Three.Q P R ∧
          P Concise.TransverseLab.Three.pe z
```

### [close_axis](ReturnContactLabActions.lean#L35)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Three.Q
      Concise.TransverseLab.Three.pe x →
    Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe x
```

### [paired_scalar](ReturnContactLabActions.lean#L39)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {A B : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop},
  pmv_pair
      Concise.TransverseLab.Three.Q A B →
    ∃ a,
      a ≠ Concise.TransverseLab.Skew.zero ∧
        ∀ (x y : Concise.TransverseLab.Three.Pt F), A x y → y = Concise.TransverseLab.Three.sm a x
```

### [hidden](ReturnContactLabActions.lean#L57)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (e f : Concise.TransverseLab.Three.Pt F),
  ¬Concise.NativeIncidencePlane.Origin Concise.TransverseLab.Three.Q e →
    ¬Concise.NativeIncidencePlane.Origin Concise.TransverseLab.Three.Q f →
      ∃ z,
        sx_quiet
            Concise.TransverseLab.Three.Q e z ∧
          sx_quiet
              Concise.TransverseLab.Three.Q f z ∧
            ¬Concise.NativeIncidencePlane.Origin Concise.TransverseLab.Three.Q z
```

### [no_base](ReturnContactLabActions.lean#L64)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {e o : Concise.TransverseLab.Three.Pt F}
  {M : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop},
  ¬cpx_base
      Concise.TransverseLab.Three.Q e o M
```

## ReturnContactLabCounter

### [nonstationary](ReturnContactLabCounter.lean#L24)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift x y →
    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Concise.TransverseLab.Three.Q x y
```

### [no_input](ReturnContactLabCounter.lean#L30)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ¬ent_datum
      Concise.TransverseLab.Three.Q
```

### [no_solution](ReturnContactLabCounter.lean#L34)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F)
  (K L :
    Concise.TransverseLab.Three.Pt F →
      Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop),
  ¬rf_solution
      Concise.TransverseLab.Three.Q x K L
```

### [counterexample](ReturnContactLabCounter.lean#L43)

Theorem · Supporting result

```lean
∃ X R e o f M D,
  (∀ (x y : X), R x y → R y x) ∧
    pmx_step
        R e o M ∧
      sx_quiet
          R e f ∧
        pmv_turn
            R D f e ∧
          (∀ (a : X),
              Concise.NativeIncidencePlane.Radial R e a →
                a = o ∨
                  ∃ H J,
                    pmv_pair
                        R H J ∧
                      (∃ x y u v,
                          D x u ∧
                            D y v ∧
                              State.Chain
                                  H R x y ∧
                                ent_same
                                  R x y u v) ∧
                        ∀ (z : X),
                          (∀ (u v : X),
                              State.Chain
                                  H R e u →
                                J u v → R z v) →
                            z = a) ∧
            (∀ (x : X),
                ∃ a V,
                  pmv_turn
                      R V x a ∧
                    Concise.NativeIncidencePlane.Radial R e a) ∧
              (∃ t,
                  ¬ent_same
                      R e t t e) ∧
                (∃ G,
                    pmv_pair
                        R G G ∧
                      State.Chain
                        G R e e) ∧
                  (∀ (A B : X → X → Prop),
                      pmv_pair
                          R A B →
                        ∀ (x y u v : X),
                          A x u →
                            B y v →
                              ent_same
                                R x y u v) ∧
                    (∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow R x y) ∧
                      (∀ (i j : X),
                          ¬Concise.NativeIncidencePlane.Origin R i →
                            ¬Concise.NativeIncidencePlane.Origin R j →
                              ∃ z,
                                sx_quiet
                                    R i z ∧
                                  sx_quiet
                                      R j z ∧
                                    ¬Concise.NativeIncidencePlane.Origin R z) ∧
                        (∀ (i j : X) (N : X → X → Prop),
                            ¬ent_frame
                                R i j N) ∧
                          ¬ent_datum
                                R ∧
                            ∀ (i : X) (K L : X → X → X → Prop),
                              ¬rf_solution
                                  R i K L
```

## ReturnContactLabEntries

### [entry_inclusion](ReturnContactLabEntries.lean#L27)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Three.Pt F},
  (∀ (P J : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop),
      pmv_pair
          Concise.TransverseLab.Three.Q P J →
        (∃ z, P x z ∧ Concise.TransverseLab.Three.Q z y) → ∃ w, P u w ∧ Concise.TransverseLab.Three.Q w v) ↔
    Concise.TransverseLab.Three.h x y = Concise.TransverseLab.Skew.zero ∨
      Concise.TransverseLab.Three.h x y = Concise.TransverseLab.Three.h u v
```

### [entry_agreement](ReturnContactLabEntries.lean#L57)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Three.Pt F},
  (∀ (P J : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop),
      pmv_pair
          Concise.TransverseLab.Three.Q P J →
        ((∃ z, P x z ∧ Concise.TransverseLab.Three.Q z y) ↔ ∃ w, P u w ∧ Concise.TransverseLab.Three.Q w v)) ↔
    Concise.TransverseLab.Three.h x y = Concise.TransverseLab.Three.h u v
```

### [entry_at_reference](ReturnContactLabEntries.lean#L74)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  Concise.TransverseLab.Three.h Concise.TransverseLab.Three.pe
      (Concise.TransverseLab.Skew.conj a, Concise.TransverseLab.Skew.zero, Concise.TransverseLab.Skew.zero) =
    a
```

### [entry_conjugate](ReturnContactLabEntries.lean#L77)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h (Concise.TransverseLab.Three.sm a x)
      (Concise.TransverseLab.Three.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a))
        y) =
    a * Concise.TransverseLab.Three.h x y * Concise.TransverseLab.Skew.inv a
```

### [entry_transport](ReturnContactLabEntries.lean#L83)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {A B : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop},
  pmv_pair
      Concise.TransverseLab.Three.Q A B →
    ∃ a,
      a ≠ Concise.TransverseLab.Skew.zero ∧
        ∀ (x y u v : Concise.TransverseLab.Three.Pt F),
          A x u →
            B y v →
              Concise.TransverseLab.Three.h u v =
                a * Concise.TransverseLab.Three.h x y * Concise.TransverseLab.Skew.inv a
```

### [exact_return](ReturnContactLabEntries.lean#L100)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Three.Pt F},
  (∀ (a b : F), a * b = b * a) →
    ∀ {A B : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop},
      pmv_pair
          Concise.TransverseLab.Three.Q A B →
        A x u →
          B y v →
            ent_same
              Concise.TransverseLab.Three.Q x y u v
```

### [directed](ReturnContactLabEntries.lean#L107)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∃ i, i ≠ Concise.TransverseLab.Skew.conj i) →
    ∃ t,
      ¬ent_same
          Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe t t Concise.TransverseLab.Three.pe
```

### [diagonal](ReturnContactLabEntries.lean#L116)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ∃ G,
    pmv_pair
        Concise.TransverseLab.Three.Q G G ∧
      State.Chain
        G Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe
```

### [target](ReturnContactLabEntries.lean#L125)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : Concise.TransverseLab.Three.Pt F),
  Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe a →
    a = Concise.TransverseLab.Three.po ∨
      ∃ H J,
        pmv_pair
            Concise.TransverseLab.Three.Q H J ∧
          (∃ x y u v,
              Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip x u ∧
                Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip y v ∧
                  State.Chain
                      H Concise.TransverseLab.Three.Q x y ∧
                    ent_same
                      Concise.TransverseLab.Three.Q x y u v) ∧
            ∀ (z : Concise.TransverseLab.Three.Pt F),
              (∀ (u v : Concise.TransverseLab.Three.Pt F),
                  State.Chain
                      H Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe u →
                    J u v → Concise.TransverseLab.Three.Q z v) →
                z = a
```

## ReturnContactLabField

### [complex_root](ReturnContactLabField.lean#L13)

Theorem · Constructed three-coordinate example and growth

```lean
∀ (x : Concise.FieldModel.Euclid.Complex), ∃ y, y * y = x
```

### [complex_unit](ReturnContactLabField.lean#L39)

Theorem · Constructed three-coordinate example and growth

```lean
∀ (x : Concise.FieldModel.Euclid.Complex),
  ∃ q, q† = q ∧ (∀ (y : Concise.FieldModel.Euclid.Complex), q * y = y * q) ∧ q * q * (𝟙 + x * x†) = 𝟙
```

### [three_skew](ReturnContactLabField.lean#L60)

Instance · Constructed three-coordinate example and growth

```lean
Concise.TransverseLab.Skew Concise.FieldModel.Euclid.Complex
```

### [three_comm](ReturnContactLabField.lean#L88)

Theorem · Constructed three-coordinate example and growth

```lean
∀ (a b : Concise.FieldModel.Euclid.Complex),
  Concise.TransverseLab.Skew.mul a b = Concise.TransverseLab.Skew.mul b a
```

### [three_phase](ReturnContactLabField.lean#L91)

Theorem · Supporting result

```lean
∃ i, i ≠ Concise.TransverseLab.Skew.conj i
```

## ReturnContactLabFrame

### [rcl_frame](ReturnContactLabFrame.lean#L38)

Def · Transverse rotation and individual contacts

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [rcl_exact](ReturnContactLabFrame.lean#L49)

Theorem · Transverse rotation and individual contacts

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rcl_frame
      Q e o M ↔
    ent_frame
      Q e o M
```

### [rcl_marked](ReturnContactLabFrame.lean#L66)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rcl_frame
      Q e o M ↔
    cpx_base
        Q e o M ∧
      rg_recur
        Q M
```

### [rcl_solution](ReturnContactLabFrame.lean#L70)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    ∃ e o M,
      rcl_frame
          Q e o M ∧
        ∀ (D : X → X → Prop),
          pmv_pair
              Q D D →
            ∀ (y u v : X),
              D e u →
                D y v →
                  ent_same
                    Q e y u v
```

## ReturnContactLabGeometry

### [act](ReturnContactLabGeometry.lean#L23)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  (Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F) →
    Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop
```

### [isometry](ReturnContactLabGeometry.lean#L25)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {g : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F},
  (∀ (y : Concise.TransverseLab.Three.Pt F), ∃ x, g x = y) →
    (∀ (x y : Concise.TransverseLab.Three.Pt F),
        Concise.TransverseLab.Three.h (g x) (g y) = Concise.TransverseLab.Three.h x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.TransverseLab.Three.Q
        Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act g)
```

### [scale_align](ReturnContactLabGeometry.lean#L34)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Three.Pt F} (a : F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Three.Q k x →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Concise.TransverseLab.Three.Q k
      (Concise.TransverseLab.Three.sm a x)
```

### [line](ReturnContactLabGeometry.lean#L52)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    State.LineMotion
      Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act (Concise.TransverseLab.Three.sm a))
```

### [scalar_pair](ReturnContactLabGeometry.lean#L65)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    sc_pair
      Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act (Concise.TransverseLab.Three.sm a))
      (Concise.TransverseLab.Three.act
        (Concise.TransverseLab.Three.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a))))
```

### [swap_action](ReturnContactLabGeometry.lean#L74)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.TransverseLab.Three.Q
    Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip)
```

### [swap_commutes](ReturnContactLabGeometry.lean#L77)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  rs_natural
    Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip)
    (Concise.TransverseLab.Three.act (Concise.TransverseLab.Three.sm a))
```

### [radial_trial](ReturnContactLabGeometry.lean#L86)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  pmv_keep
    Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.po
    (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip)
```

### [translated](ReturnContactLabGeometry.lean#L113)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ex_shift
    Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.po
    (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift)
```

### [no_fixed](ReturnContactLabGeometry.lean#L144)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  rg_recur
    Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift)
```

### [silent](ReturnContactLabGeometry.lean#L151)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {y x : Concise.TransverseLab.Three.Pt F},
  x ≠ Concise.TransverseLab.Three.po →
    Concise.TransverseLab.Three.h x y = Concise.TransverseLab.Skew.zero →
      sx_quiet
        Concise.TransverseLab.Three.Q x y
```

### [transverse](ReturnContactLabGeometry.lean#L159)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  sx_quiet
    Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pf
```

### [to_mark](ReturnContactLabGeometry.lean#L163)

Theorem · Supporting result

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  ∃ a V,
    pmv_turn
        Concise.TransverseLab.Three.Q V x a ∧
      Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe a
```

## ReturnContactLabGrowth

### [growing](ReturnContactLabGrowth.lean#L27)

Theorem · Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ∃ x y S,
    x 0 = Concise.TransverseLab.Three.po ∧
      (∀ (n : Nat), Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift (x n) (x (n + 1))) ∧
        (∀ (j n : Nat), x j = x n → j = n) ∧
          (∀ (j n : Nat), y j = y n → j = n) ∧
            (∀ (j n : Nat), x j ≠ y n) ∧
              (∀ (j n : Nat), Concise.TransverseLab.Three.Q (x j) (y n) ↔ j = n + 1) ∧
                (∀ (n : Nat) (z : Concise.TransverseLab.Three.Pt F),
                    S n z ↔ ∃ j, j ≤ n ∧ (z = x j ∨ z = y j)) ∧
                  ∀ (n : Nat),
                    (∀ (z : Concise.TransverseLab.Three.Pt F), S n z → S (n + 1) z) ∧
                      (∀ (z : Concise.TransverseLab.Three.Pt F),
                          S (n + 1) z ∧ ¬S n z ↔ z = x (n + 1) ∨ z = y (n + 1)) ∧
                        (∀ (v w : Concise.TransverseLab.Three.Pt F),
                            S n v →
                              S n w →
                                (S (n + 1) v ∧ S (n + 1) w ∧ Concise.TransverseLab.Three.Q v w ↔
                                  S n v ∧ S n w ∧ Concise.TransverseLab.Three.Q v w)) ∧
                          ¬S n (x (n + 1)) ∧ S n (y n) ∧ Concise.TransverseLab.Three.Q (x (n + 1)) (y n)
```

### [collision](ReturnContactLabGrowth.lean#L85)

Theorem · Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ∃ x y u v,
    Concise.TransverseLab.Three.Q x Concise.TransverseLab.Three.pe ∧
      Concise.TransverseLab.Three.Q y Concise.TransverseLab.Three.pe ∧
        Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift x u ∧
          Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift y v ∧
            sx_quiet
                Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pf u ∧
              sx_quiet
                  Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pf v ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Concise.TransverseLab.Three.Q x y
```

## ReturnContactLabPin

### [rcl_detect](ReturnContactLabPin.lean#L37)

Theorem · Transverse rotation and individual contacts, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
          D f e →
            ∀ (u : X),
              (∃ t, Concise.NativeIncidencePlane.Radial Q f t ∧ Q u t) ∨
                sx_quiet
                  Q f u
```

### [rcl_pin](ReturnContactLabPin.lean#L52)

Theorem · Metric calibration and derived asymmetry, Transverse rotation and individual contacts, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M : X → X → Prop},
  cpx_base
      Q e o M →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        pmv_turn
            Q D f e →
          pmv_keep
              Q e o D →
            (∀ (x u : X),
                M x u →
                  Q x e →
                    ∃ a V,
                      pmv_turn
                          Q V x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
                          (sx_quiet
                              Q f u →
                            ∀ (y v : X),
                              M y v →
                                Q y e →
                                  sx_quiet
                                      Q f v →
                                    ∃ b,
                                      pmv_turn
                                          Q V y b ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q
                                          e b)) →
              M x u →
                Q x e →
                  sx_quiet
                      Q f u →
                    Concise.NativeIncidencePlane.Radial Q e x
```

## ReturnContactLabSpace

### [pair_eq](ReturnContactLabSpace.lean#L8)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {A B : Type} {a c : A} {b d : B}, a = c → b = d → (a, b) = (c, d)
```

### [Pt](ReturnContactLabSpace.lean#L11)

Abbrev · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
Type → Type
```

### [h](ReturnContactLabSpace.lean#L13)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → F
```

### [sm](ReturnContactLabSpace.lean#L14)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  [Concise.TransverseLab.Skew F] → F → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [Q](ReturnContactLabSpace.lean#L15)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop
```

### [po](ReturnContactLabSpace.lean#L16)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F
```

### [pe](ReturnContactLabSpace.lean#L17)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F
```

### [pf](ReturnContactLabSpace.lean#L18)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F
```

### [pg](ReturnContactLabSpace.lean#L19)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F
```

### [flip](ReturnContactLabSpace.lean#L20)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [swap](ReturnContactLabSpace.lean#L21)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [shift](ReturnContactLabSpace.lean#L22)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [head](ReturnContactLabSpace.lean#L23)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Pt F
```

### [include2](ReturnContactLabSpace.lean#L24)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} → [Concise.TransverseLab.Skew F] → Concise.TransverseLab.Pt F → Concise.TransverseLab.Three.Pt F
```

### [h_head](ReturnContactLabSpace.lean#L26)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h x y =
    Concise.TransverseLab.h (Concise.TransverseLab.Three.head x) (Concise.TransverseLab.Three.head y) +
      x.snd.snd * Concise.TransverseLab.Skew.conj y.snd.snd
```

### [head_pair](ReturnContactLabSpace.lean#L29)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F)
  (w : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.Three.h x (Concise.TransverseLab.Three.include2 w) =
    Concise.TransverseLab.h (Concise.TransverseLab.Three.head x) w
```

### [h_zero](ReturnContactLabSpace.lean#L35)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h Concise.TransverseLab.Three.po x = Concise.TransverseLab.Skew.zero
```

### [h_e](ReturnContactLabSpace.lean#L39)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h x Concise.TransverseLab.Three.pe = x.fst
```

### [h_f](ReturnContactLabSpace.lean#L42)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h x Concise.TransverseLab.Three.pf = x.snd.fst
```

### [h_g](ReturnContactLabSpace.lean#L45)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h x Concise.TransverseLab.Three.pg = x.snd.snd
```

### [h_sym](ReturnContactLabSpace.lean#L49)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Three.h x y) = Concise.TransverseLab.Three.h y x
```

### [sym](ReturnContactLabSpace.lean#L53)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.Q x y → Concise.TransverseLab.Three.Q y x
```

### [h_left](ReturnContactLabSpace.lean#L58)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h (Concise.TransverseLab.Three.sm a x) y = a * Concise.TransverseLab.Three.h x y
```

### [h_right](ReturnContactLabSpace.lean#L63)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h x (Concise.TransverseLab.Three.sm a y) =
    Concise.TransverseLab.Three.h x y * Concise.TransverseLab.Skew.conj a
```

### [h_flip](ReturnContactLabSpace.lean#L66)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h (Concise.TransverseLab.Three.flip x) (Concise.TransverseLab.Three.flip y) =
    Concise.TransverseLab.Three.h x y
```

### [h_swap](ReturnContactLabSpace.lean#L69)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h (Concise.TransverseLab.Three.swap x) (Concise.TransverseLab.Three.swap y) =
    Concise.TransverseLab.Three.h x y
```

### [h_shift](ReturnContactLabSpace.lean#L72)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x k : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.h (Concise.TransverseLab.Three.shift x) k =
    Concise.TransverseLab.Skew.conj k.fst + Concise.TransverseLab.Three.h x k
```

### [sm_mul](ReturnContactLabSpace.lean#L77)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a b : F) (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.sm a (Concise.TransverseLab.Three.sm b x) =
    Concise.TransverseLab.Three.sm (a * b) x
```

### [sm_one](ReturnContactLabSpace.lean#L80)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.sm Concise.TransverseLab.Skew.one x = x
```

### [radial_sm](ReturnContactLabSpace.lean#L83)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (c : F) (k : Concise.TransverseLab.Three.Pt F),
  k = Concise.TransverseLab.Three.sm c k ∨
    ¬∃ z,
        Concise.TransverseLab.Three.Q k z ∧
          Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.sm c k) z
```

### [eliminate](ReturnContactLabSpace.lean#L96)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Three.Pt F},
  k.fst ≠ Concise.TransverseLab.Skew.zero →
    (¬∃ z, Concise.TransverseLab.Three.Q k z ∧ Concise.TransverseLab.Three.Q x z) →
      ∃ c, x = Concise.TransverseLab.Three.sm c k
```

### [dep](ReturnContactLabSpace.lean#L112)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x : Concise.TransverseLab.Three.Pt F},
  k ≠ Concise.TransverseLab.Three.po →
    (k = x ∨ ¬∃ z, Concise.TransverseLab.Three.Q k z ∧ Concise.TransverseLab.Three.Q x z) →
      ∃ c, x = Concise.TransverseLab.Three.sm c k
```

### [probe](ReturnContactLabSpace.lean#L132)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x k : Concise.TransverseLab.Three.Pt F},
  Concise.TransverseLab.Three.h x k ≠ Concise.TransverseLab.Skew.zero →
    ∃ c, Concise.TransverseLab.Three.Q x (Concise.TransverseLab.Three.sm c k)
```

### [same_half](ReturnContactLabSpace.lean#L138)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Three.Pt F},
  (∀ (w : Concise.TransverseLab.Three.Pt F),
      (k = w ∨ ¬∃ z, Concise.TransverseLab.Three.Q k z ∧ Concise.TransverseLab.Three.Q w z) →
        Concise.TransverseLab.Three.Q x w → Concise.TransverseLab.Three.Q y w) →
    Concise.TransverseLab.Three.h x k ≠ Concise.TransverseLab.Skew.zero →
      Concise.TransverseLab.Three.h x k = Concise.TransverseLab.Three.h y k
```

### [same_value](ReturnContactLabSpace.lean#L154)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Three.Pt F},
  (∀ (w : Concise.TransverseLab.Three.Pt F),
      (k = w ∨ ¬∃ z, Concise.TransverseLab.Three.Q k z ∧ Concise.TransverseLab.Three.Q w z) →
        (Concise.TransverseLab.Three.Q x w ↔ Concise.TransverseLab.Three.Q y w)) →
    Concise.TransverseLab.Three.h x k = Concise.TransverseLab.Three.h y k
```

### [same_of_value](ReturnContactLabSpace.lean#L163)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {k x y : Concise.TransverseLab.Three.Pt F},
  k ≠ Concise.TransverseLab.Three.po →
    Concise.TransverseLab.Three.h x k = Concise.TransverseLab.Three.h y k →
      ∀ (w : Concise.TransverseLab.Three.Pt F),
        (k = w ∨ ¬∃ z, Concise.TransverseLab.Three.Q k z ∧ Concise.TransverseLab.Three.Q w z) →
          (Concise.TransverseLab.Three.Q x w ↔ Concise.TransverseLab.Three.Q y w)
```

### [row_eq](ReturnContactLabSpace.lean#L169)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y : Concise.TransverseLab.Three.Pt F},
  (∀ (w : Concise.TransverseLab.Three.Pt F),
      Concise.TransverseLab.Three.Q x w ↔ Concise.TransverseLab.Three.Q y w) →
    x = y
```

## ReturnContactLabSplit

### [rcl_split](ReturnContactLabSplit.lean#L38)

Theorem · Transverse rotation and individual contacts, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x u : X} {D M G : X → X → Prop},
  cpx_base
      Q e o M →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        pmv_turn
            Q D f e →
          pmv_keep
              Q e o D →
            (∀ (x u : X),
                M x u →
                  Q x e →
                    ∃ a V,
                      pmv_turn
                          Q V x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
                          (sx_quiet
                              Q f u →
                            ∀ (y v : X),
                              M y v →
                                Q y e →
                                  sx_quiet
                                      Q f v →
                                    ∃ b,
                                      pmv_turn
                                          Q V y b ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q
                                          e b)) →
              pmv_pair
                  Q G G →
                G e k →
                  Q k e →
                    M x u →
                      (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q u t) ∨
                        x = k ∨
                          Q x e ∧
                            ∃ t a V,
                              Concise.NativeIncidencePlane.Radial Q f t ∧
                                Q u t ∧
                                  pmv_turn
                                      Q V x a ∧
                                    Concise.NativeIncidencePlane.Radial Q e a
```

### [rcl_restore](ReturnContactLabSplit.lean#L61)

Theorem · Transverse rotation and individual contacts

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {M G : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sx_quiet
            Q e f →
          pmv_pair
              Q G G →
            G e k →
              Q k e →
                (∀ (x u : X),
                    M x u →
                      (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q u t) ∨
                        x = k ∨
                          Q x e ∧
                            ∃ t a V,
                              Concise.NativeIncidencePlane.Radial Q f t ∧
                                Q u t ∧
                                  pmv_turn
                                      Q V x a ∧
                                    Concise.NativeIncidencePlane.Radial Q e a) →
                  pmx_step
                      Q e o M ∧
                    ∀ (x u : X),
                      M x u →
                        Q x e →
                          ∃ a V,
                            pmv_turn
                                Q V x a ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
                                (sx_quiet
                                    Q f u →
                                  ∀ (y v : X),
                                    M y v →
                                      Q y e →
                                        sx_quiet
                                            Q f v →
                                          ∃ b,
                                            pmv_turn
                                                Q V y b ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
                                                Q e b)
```

## ReturnContactLabTurns

### [rotate2](ReturnContactLabTurns.lean#L12)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Pt F),
  ∃ g,
    (∀ (y : Concise.TransverseLab.Pt F), ∃ z, g z = y) ∧
      (∀ (y z : Concise.TransverseLab.Pt F),
          Concise.TransverseLab.h (g y) (g z) = Concise.TransverseLab.h y z) ∧
        g Concise.TransverseLab.po = Concise.TransverseLab.po ∧ (g x).snd = Concise.TransverseLab.Skew.zero
```

### [tailMap](ReturnContactLabTurns.lean#L35)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  (Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F) →
    Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [headMap](ReturnContactLabTurns.lean#L38)

Def · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
{F : Type} →
  (Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F) →
    Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F
```

### [tail_turn](ReturnContactLabTurns.lean#L41)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  ∃ g,
    (∀ (y : Concise.TransverseLab.Three.Pt F), ∃ z, g z = y) ∧
      (∀ (y z : Concise.TransverseLab.Three.Pt F),
          Concise.TransverseLab.Three.h (g y) (g z) = Concise.TransverseLab.Three.h y z) ∧
        (∀ (a : F),
            g (a, Concise.TransverseLab.Skew.zero, Concise.TransverseLab.Skew.zero) =
              (a, Concise.TransverseLab.Skew.zero, Concise.TransverseLab.Skew.zero)) ∧
          (g x).snd.snd = Concise.TransverseLab.Skew.zero
```

### [head_turn](ReturnContactLabTurns.lean#L52)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  ∃ g,
    (∀ (y : Concise.TransverseLab.Three.Pt F), ∃ z, g z = y) ∧
      (∀ (y z : Concise.TransverseLab.Three.Pt F),
          Concise.TransverseLab.Three.h (g y) (g z) = Concise.TransverseLab.Three.h y z) ∧
        (g x).snd.fst = Concise.TransverseLab.Skew.zero ∧ (g x).snd.snd = x.snd.snd
```

### [turn](ReturnContactLabTurns.lean#L64)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  ∃ g,
    (∀ (y : Concise.TransverseLab.Three.Pt F), ∃ z, g z = y) ∧
      (∀ (y z : Concise.TransverseLab.Three.Pt F),
          Concise.TransverseLab.Three.h (g y) (g z) = Concise.TransverseLab.Three.h y z) ∧
        ∃ a, g x = (a, Concise.TransverseLab.Skew.zero, Concise.TransverseLab.Skew.zero)
```

### [third](ReturnContactLabTurns.lean#L78)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : Concise.TransverseLab.Three.Pt F),
  ∃ z,
    Concise.TransverseLab.Three.h x z = Concise.TransverseLab.Skew.zero ∧
      Concise.TransverseLab.Three.h y z = Concise.TransverseLab.Skew.zero ∧
        ∃ w, Concise.TransverseLab.Three.Q z w
```

### [paired](ReturnContactLabTurns.lean#L94)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {a : F},
  a ≠ Concise.TransverseLab.Skew.zero →
    ∀ (x y : Concise.TransverseLab.Three.Pt F),
      Concise.TransverseLab.Three.Q x y ↔
        Concise.TransverseLab.Three.Q (Concise.TransverseLab.Three.sm a x)
          (Concise.TransverseLab.Three.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a))
            y)
```

### [kept](ReturnContactLabTurns.lean#L107)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x : Concise.TransverseLab.Three.Pt F},
  (∀ (y : Concise.TransverseLab.Three.Pt F),
      Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe y → Concise.TransverseLab.Three.Q x y) →
    x = Concise.TransverseLab.Three.pe
```

## ReturnSingleAxis

### [sgl_axis](ReturnSingleAxis.lean#L36)

Def · Modular input, One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [sgl_witness](ReturnSingleAxis.lean#L40)

Theorem · One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e a x y : X} {H J : X → X → Prop},
  pmv_pair
      Q H J →
    State.Chain
        H Q e x →
      J x y →
        (∀ (z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z → Q z y → z = a) →
          State.Chain
              H H e a ∧
            Q a y ∧ ∀ (z : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a z → z = a
```

### [sgl_reach](ReturnSingleAxis.lean#L53)

Theorem · One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  sgl_axis
      Q e o →
    ∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a
```

### [sgl_distinct](ReturnSingleAxis.lean#L60)

Theorem · One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  (∀ (x y : X), Q x y → Q y x) →
    (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      sgl_axis
          Q e o →
        pj_axis
          Q e o
```

### [sgl_pin](ReturnSingleAxis.lean#L68)

Theorem · One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a k x y : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q H J →
      State.Chain
          H H e a →
        Q e k →
          J k x →
            J x y →
              State.Chain
                  H Q e x ∧
                ∀ (z : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z → Q z y → z = a
```

### [sgl_required](ReturnSingleAxis.lean#L80)

Theorem · One positive contact and radial restoration, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    sgl_axis
      Q e o
```

## ReturnSingleCell

### [sgl_match](ReturnSingleCell.lean#L36)

Def · One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [sgl_reuse](ReturnSingleCell.lean#L41)

Theorem · One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {H J : X → X → Prop},
  (∀ (a b : X), Q a b → Q b a) →
    sc_pair
        Q H J →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
          State.Chain
              H Q x y →
            State.Chain
              H Q u v
```

### [sgl_one](ReturnSingleCell.lean#L48)

Theorem · One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (Concise.ContactInput.datum Q ↔
        sgl_match
          Q x y)
```

### [sgl_choose](ReturnSingleCell.lean#L71)

Theorem · One common positive probe for each pair of motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ∃ t,
      ¬ent_same
            Q e t t e ∧
        (Concise.ContactInput.datum Q ↔
          sgl_match
            Q e t)
```

### [sgl_every](ReturnSingleCell.lean#L77)

Theorem · One common positive probe for each pair of motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y u v : X} {M A B : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      sgl_match
          Q x y →
        pmv_pair
            Q A B →
          A a u →
            B b v →
              ent_same
                Q a b u v
```

## ReturnSingleCounter

### [single_complex](ReturnSingleCounter.lean#L20)

Theorem · Constructed three-coordinate example and growth

```lean
have R := Concise.TransverseLab.Three.Q;
have M := Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift;
(∀ (x y : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex), R x y → R y x) ∧
  pmx_map
      R M ∧
    M Concise.TransverseLab.Three.po Concise.TransverseLab.Three.pe ∧
      sgl_axis
          R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.po ∧
        sx_quiet
            R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pf ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R R
              (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip) ∧
            Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip Concise.TransverseLab.Three.pf
                Concise.TransverseLab.Three.pe ∧
              sgl_row
                  R Concise.TransverseLab.Three.pe
                  (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip) ∧
                (∀ (x : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                    M x Concise.TransverseLab.Three.po →
                      ent_same
                        R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe x x) ∧
                  (∀ (x u : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                      M x u →
                        (∃ t,
                            Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe t ∧ R u t) ∨
                          R x Concise.TransverseLab.Three.pe ∧
                            (Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe x ∧
                                ent_same
                                  R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe x x ∨
                              ∃ a V,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R R V ∧
                                  V x a ∧
                                    Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe a)) ∧
                    (∀
                        (A B :
                          Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex →
                            Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex → Prop),
                        pmv_pair
                            R A B →
                          ∀ (x y u v : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                            A x u →
                              B y v →
                                ent_same
                                  R x y u v) ∧
                      ¬sgl_step
                            R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pf M ∧
                        (∀ (e o : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex)
                            (N :
                              Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex →
                                Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex → Prop),
                            ¬sgl_frame
                                R e o N) ∧
                          ¬sgl_datum
                              R
```

### [growth_complex](ReturnSingleCounter.lean#L34)

Theorem · Constructed three-coordinate example and growth

```lean
∃ x y S,
  x 0 = Concise.TransverseLab.Three.po ∧
    (∀ (n : Nat), Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift (x n) (x (n + 1))) ∧
      (∀ (j n : Nat), x j = x n → j = n) ∧
        (∀ (j n : Nat), y j = y n → j = n) ∧
          (∀ (j n : Nat), x j ≠ y n) ∧
            (∀ (j n : Nat), Concise.TransverseLab.Three.Q (x j) (y n) ↔ j = n + 1) ∧
              (∀ (n : Nat) (z : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                  S n z ↔ ∃ j, j ≤ n ∧ (z = x j ∨ z = y j)) ∧
                ∀ (n : Nat),
                  (∀ (z : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                      S n z → S (n + 1) z) ∧
                    (∀ (z : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                        S (n + 1) z ∧ ¬S n z ↔ z = x (n + 1) ∨ z = y (n + 1)) ∧
                      (∀ (v w : Concise.TransverseLab.Three.Pt Concise.FieldModel.Euclid.Complex),
                          S n v →
                            S n w →
                              (S (n + 1) v ∧ S (n + 1) w ∧ Concise.TransverseLab.Three.Q v w ↔
                                S n v ∧ S n w ∧ Concise.TransverseLab.Three.Q v w)) ∧
                        ¬S n (x (n + 1)) ∧ S n (y n) ∧ Concise.TransverseLab.Three.Q (x (n + 1)) (y n)
```

## ReturnSingleFailure

### [sgl_failure](ReturnSingleFailure.lean#L35)

Theorem · Growing quaternion example

```lean
∃ X Q e o M,
  sgl_frame
      Q e o M ∧
    (∀ (x y : X),
        ∃ t,
          ent_kernel
              Q e x y t ∧
            ∀ (z : X),
              ent_kernel
                  Q e x y z →
                z = t) ∧
      (∃ k,
          Concise.NativeIncidencePlane.Radial Q e k ∧
            ∀ (x y : X),
              Q x y ↔
                ent_kernel
                  Q e x y k) ∧
        (∀ (x y : X),
            ¬ent_same
                  Q x y y x →
              ¬sgl_match
                  Q x y) ∧
          ¬Concise.ContactInput.datum Q ∧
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
                                          S n w →
                                            (S (n + 1) v ∧ S (n + 1) w ∧ Q v w ↔ S n v ∧ S n w ∧ Q v w)) ∧
                                      ¬S n (x (n + 1)) ∧ S n (y n) ∧ Q (x (n + 1)) (y n)
```

## ReturnSingleFrame

### [sgl_row](ReturnSingleFrame.lean#L36)

Def · Modular input, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [sgl_frame](ReturnSingleFrame.lean#L39)

Def · Modular input, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [sgl_forward](ReturnSingleFrame.lean#L43)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    sgl_frame
      Q e o M
```

### [sgl_upgrade](ReturnSingleFrame.lean#L64)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬rb_still
          Q e →
      ent_frame
        Q e o M
```

## ReturnSingleInput

### [datum](ReturnSingleInput.lean#L8)

Def · Standalone input, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → Prop
```

## ReturnSingleLiteral

### [sgl_literal](ReturnSingleLiteral.lean#L37)

Theorem · Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    sgl_datum
      Q
```

### [sgl_previous](ReturnSingleLiteral.lean#L54)

Theorem · Equivalence of the standalone statements, Full recovery and paired recording, Unconditional existence

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.datum Q ↔ Concise.ReturnInput.datum Q
```

### [sgl_solution](ReturnSingleLiteral.lean#L58)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
```

### [sgl_exists](ReturnSingleLiteral.lean#L62)

Theorem · Unconditional existence

```lean
∃ X Q, Concise.ContactInput.datum Q
```

## ReturnSingleMetric

### [sgl_metric](ReturnSingleMetric.lean#L38)

Theorem · Metric calibration and derived asymmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M ↔
    ent_base
        Q e o M ∧
      ∀ (k : X),
        M k o →
          ent_same
            Q e e k k
```

### [sgl_direction](ReturnSingleMetric.lean#L46)

Theorem · Metric calibration and derived asymmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_base
      Q e o M →
    (∀ (k : X),
        M k o →
          ent_same
            Q e e k k) →
      (∃ t,
          ¬ent_same
              Q e t t e) ∧
        ∃ G,
          pmv_pair
              Q G G ∧
            State.Chain
              G Q e e
```

### [sgl_moving](ReturnSingleMetric.lean#L51)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_base
      Q e o M →
    ¬rb_still
          Q e ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

## ReturnSinglePositive

### [sgl_live](ReturnSinglePositive.lean#L35)

Theorem · One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      ∃ H J,
        pmv_pair
            Q H J ∧
          State.Chain
            H Q x y
```

### [sgl_signal](ReturnSinglePositive.lean#L47)

Theorem · One common positive probe for each pair of motions, Selection of both tables at the marked point, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M A B : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      pmv_pair
          Q A B →
        A x u →
          A y v →
            ∃ H J,
              pmv_pair
                  Q H J ∧
                State.Chain
                  H Q u v
```

### [sgl_compare](ReturnSinglePositive.lean#L59)

Def · Supporting result

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

## ReturnSingleRecovery

### [sgl_arithmetic](ReturnSingleRecovery.lean#L35)

Theorem · Arithmetic from the standalone input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e o M D N,
      sgl_frame
          Q e o M ∧
        (D = Eq ∧ N = M ∨
            Q e e ∧
              D =
                  po_neg
                    Q o ∧
                N =
                  State.Chain
                    (po_neg
                      Q o)
                    M) ∧
          (∀ (x y : X),
              ∃ t,
                ent_kernel
                    Q e x y t ∧
                  ∀ (z : X),
                    ent_kernel
                        Q e x y z →
                      z = t) ∧
            (∃ k,
                Concise.NativeIncidencePlane.Radial Q e k ∧
                  ∀ (x y : X),
                    Q x y ↔
                      ent_kernel
                        Q e x y k) ∧
              (∀ (x y t : X),
                  ent_kernel
                      Q e x y t ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e y x t) ∧
                ∃ Y R F E I O,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F ∧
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
                                          (ent_mul
                                                (ent_kernel
                                                  Q e)
                                                e a b z ↔
                                              Concise.NativeIncidencePlane.Times R E I a' b' z') ∧
                                            (ent_add
                                                (ent_kernel
                                                  Q e)
                                                e o N a b z ↔
                                              Concise.NativeIncidencePlane.Plus R E I a' b' z')
```

### [sgl_test](ReturnSingleRecovery.lean#L50)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (sgl_match
          Q x y ↔
        sgl_compare
          Q x y)
```

### [sgl_one_iff](ReturnSingleRecovery.lean#L66)

Theorem · One common positive probe for each pair of motions

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q ↔
    ∃ e o M,
      sgl_frame
          Q e o M ∧
        ∃ t,
          ¬ent_same
                Q e t t e ∧
            sgl_match
              Q e t
```

### [sgl_fixed](ReturnSingleRecovery.lean#L78)

Theorem · Selection of both tables at the marked point

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ¬ent_same
          Q x y y x →
      (sgl_match
          Q x y ↔
        rf_solution
          Q e (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false))
```

## ReturnSingleReduced

### [sgl_weak](ReturnSingleReduced.lean#L35)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    still_weak
      Q e o M
```

### [sgl_exact](ReturnSingleReduced.lean#L50)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M ↔
    ent_frame
      Q e o M
```

### [sgl_derived](ReturnSingleReduced.lean#L53)

Theorem · Equivalent frame at fixed marks, One common positive probe for each pair of motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o ∧
      (∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A) ∧
        (∃ t,
            ¬ent_same
                Q e t t e) ∧
          ∃ G,
            pmv_pair
                Q G G ∧
              State.Chain
                G Q e e
```

### [sgl_datum](ReturnSingleReduced.lean#L59)

Def · Modular input, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [sgl_iff](ReturnSingleReduced.lean#L62)

Theorem · Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop},
  sgl_datum
      Q ↔
    ent_datum
      Q
```

### [sgl_equation](ReturnSingleReduced.lean#L66)

Theorem · Selection of both tables at the marked point

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (sgl_datum
          Q ∧
        ∃ o M,
          sgl_frame
            Q e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
```

## ReturnSingleStage

### [sgl_stage](ReturnSingleStage.lean#L37)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sgl_axis
          Q e o →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              (∀ (H J : X → X → Prop),
                  pmv_pair
                      Q H J →
                    ∀ (x u v : X),
                      D e u →
                        D x v →
                          State.Chain
                              H Q e x →
                            State.Chain
                              H Q u v) →
                (∀ (x : X),
                    Q x e →
                      ∃ a V,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                          V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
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
                    ¬rb_still
                          Q e →
                      cpx_base
                        Q e o M
```

## ReturnSingleStep

### [sgl_step](ReturnSingleStep.lean#L37)

Def · Modular input, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [sgl_project](ReturnSingleStep.lean#L43)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X},
  sgl_axis
      Q e o →
    Q x t →
      Q y t →
        Concise.NativeIncidencePlane.Radial Q e x →
          Concise.NativeIncidencePlane.Radial Q e y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [sgl_local](ReturnSingleStep.lean#L53)

Theorem · Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sx_quiet
            Q e f →
          sgl_axis
              Q e o →
            sgl_step
                Q e f M →
              pmx_step
                  Q e o M ∧
                (∀ (x : X),
                    Q x e →
                      ∃ a V,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                          V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) ∧
                  (∀ (x y u v : X),
                      M x u →
                        M y v →
                          Q x e →
                            Q y e →
                              sx_quiet
                                  Q f u →
                                sx_quiet
                                    Q f v →
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
                    (Concise.NativeIncidencePlane.Origin Q o →
                      ∀ (x : X),
                        M x o →
                          ent_same
                            Q e e x x)
```

## ReturnSingleThird

### [single_axis](ReturnSingleThird.lean#L24)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  sgl_axis
    Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.po
```

### [single_swap](ReturnSingleThird.lean#L40)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  sgl_row
    Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe
    (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip)
```

### [single_turn](ReturnSingleThird.lean#L47)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  ∃ a V,
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.TransverseLab.Three.Q
        Concise.TransverseLab.Three.Q V ∧
      V x a ∧
        Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe a
```

### [single_unit](ReturnSingleThird.lean#L54)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x : Concise.TransverseLab.Three.Pt F),
  Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift x Concise.TransverseLab.Three.po →
    ent_same
      Concise.TransverseLab.Three.Q Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe x x
```

### [single_obstruction](ReturnSingleThird.lean#L66)

Theorem · Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  (∀ (a b : F), a * b = b * a) →
    have R := Concise.TransverseLab.Three.Q;
    have M := Concise.TransverseLab.Three.act Concise.TransverseLab.Three.shift;
    (∀ (x y : Concise.TransverseLab.Three.Pt F), R x y → R y x) ∧
      pmx_map
          R M ∧
        M Concise.TransverseLab.Three.po Concise.TransverseLab.Three.pe ∧
          sgl_axis
              R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.po ∧
            sx_quiet
                R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pf ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R R
                  (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip) ∧
                Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip
                    Concise.TransverseLab.Three.pf Concise.TransverseLab.Three.pe ∧
                  sgl_row
                      R Concise.TransverseLab.Three.pe
                      (Concise.TransverseLab.Three.act Concise.TransverseLab.Three.flip) ∧
                    (∀ (x : Concise.TransverseLab.Three.Pt F),
                        M x Concise.TransverseLab.Three.po →
                          ent_same
                            R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe x x) ∧
                      (∀ (x u : Concise.TransverseLab.Three.Pt F),
                          M x u →
                            (∃ t,
                                Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe t ∧
                                  R u t) ∨
                              R x Concise.TransverseLab.Three.pe ∧
                                (Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe x ∧
                                    ent_same
                                      R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pe x x ∨
                                  ∃ a V,
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R R V ∧
                                      V x a ∧
                                        Concise.NativeIncidencePlane.Radial R Concise.TransverseLab.Three.pe
                                          a)) ∧
                        (∀ (A B : Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop),
                            pmv_pair
                                R A B →
                              ∀ (x y u v : Concise.TransverseLab.Three.Pt F),
                                A x u →
                                  B y v →
                                    ent_same
                                      R x y u v) ∧
                          ¬sgl_step
                                R Concise.TransverseLab.Three.pe Concise.TransverseLab.Three.pf M ∧
                            (∀ (e o : Concise.TransverseLab.Three.Pt F)
                                (N :
                                  Concise.TransverseLab.Three.Pt F → Concise.TransverseLab.Three.Pt F → Prop),
                                ¬sgl_frame
                                    R e o N) ∧
                              ¬sgl_datum
                                  R
```

## ReturnSingleTower

### [sgl_full](ReturnSingleTower.lean#L37)

Theorem · Full recovery and paired recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    (∀ (P : X → X → Prop),
        pmx_map
            Q P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P) ∧
      ∃ e o M D N,
        have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
        sgl_frame
            Q e o M ∧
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
                              sgl_frame
                                  (State.Links
                                    K)
                                  e o N ∧
                                sgl_frame
                                    (State.Links
                                      L)
                                    e o
                                    (State.Chain
                                      (po_neg
                                        P o)
                                      N) ∧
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
                                                  Concise.ContactInput.datum
                                                      (State.Links
                                                        K) ∧
                                                    Concise.ContactInput.datum
                                                        (State.Links
                                                          L) ∧
                                                      (∀ (n m : Nat),
                                                          fold_record
                                                            K n
                                                            (fold_record
                                                              L m
                                                              (Concise.ContactInput.datum Q ∧
                                                                sgl_frame
                                                                    Q e o M ∧
                                                                  sgl_frame
                                                                      (State.Links
                                                                        K)
                                                                      e o N ∧
                                                                    sgl_frame
                                                                        (State.Links
                                                                          L)
                                                                        e o
                                                                        (State.Chain
                                                                          (po_neg
                                                                            P o)
                                                                          N) ∧
                                                                      rf_solution
                                                                          Q e K L ∧
                                                                        Concise.ContactInput.datum
                                                                            (State.Links
                                                                              K) ∧
                                                                          Concise.ContactInput.datum
                                                                              (State.Links
                                                                                L) ∧
                                                                            ∀ (T : Prop) (j k : Nat),
                                                                              fold_record
                                                                                  K j
                                                                                  (fold_record
                                                                                    L k T) ↔
                                                                                T))) ∧
                                                        ∃ Y R G E F, ⋯
```

### [sgl_membership](ReturnSingleTower.lean#L99)

Theorem · Meaning of membership

```lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  ((∀ (e : X) (K L : X → X → X → Prop),
        rf_solution
            Q e K L →
          fold_record
            K n
            (fold_record
              L m P)) ↔
      Concise.ContactInput.datum Q → P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      Concise.ContactInput.datum Q ∧ P)
```

## ReturnSingleTurn

### [sgl_rotate](ReturnSingleTurn.lean#L36)

Theorem · Transverse rotation and individual contacts, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cpx_base
      Q e o M →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        pmv_turn
            Q D f e →
          pmv_keep
              Q e o D →
            (∀ (x u : X),
                M x u →
                  Q x e →
                    ∃ a V,
                      pmv_turn
                          Q V x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧
                          (sx_quiet
                              Q f u →
                            ∀ (y v : X),
                              M y v →
                                Q y e →
                                  sx_quiet
                                      Q f v →
                                    ∃ b,
                                      pmv_turn
                                          Q V y b ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q
                                          e b)) →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                ∀ (x y u v : X),
                  D x u →
                    D y v →
                      ent_same
                        Q x y u v
```

## ReturnSingleUnit

### [sgl_unit](ReturnSingleUnit.lean#L37)

Theorem · Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e k →
      Q k e →
        (ent_same
            Q e e k k ↔
          ∃ G,
            pmv_pair
                Q G G ∧
              G e k)
```

### [sgl_calibrate](ReturnSingleUnit.lean#L62)

Theorem · Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (rg_recur
        Q M ↔
      ∀ (k : X),
        M k o →
          ent_same
            Q e e k k)
```

## ReturnStillCount

### [still_route](ReturnStillCount.lean#L37)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {f a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
            ∀ (x t : X),
              ∃ T z,
                pmx_map
                    Q T ∧
                  T x z ∧
                    Concise.NativeIncidencePlane.Same Q a z t ∧ Concise.NativeIncidencePlane.Same Q f x z
```

### [still_single](ReturnStillCount.lean#L53)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      mt_st_dir
          Q f g →
        ∀ (p : X),
          (∀ (x : X),
              Concise.NativeIncidencePlane.Same Q e p x →
                Concise.NativeIncidencePlane.Same Q f p x →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p x) →
            still_rot
                Q M →
              (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q e x y) →
                (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                  still_rot
                      Q N →
                    (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                      (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q e x y) →
                        ∀ {i j : X},
                          Concise.NativeIncidencePlane.Same Q e i j →
                            Concise.NativeIncidencePlane.Same Q f i j →
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j
```

### [still_change](ReturnStillCount.lean#L73)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      mt_st_dir
          Q f g →
        ∀ (p : X),
          (∀ (x : X),
              Concise.NativeIncidencePlane.Same Q e p x →
                Concise.NativeIncidencePlane.Same Q f p x →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p x) →
            still_rot
                Q M →
              (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q e x y) →
                (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                  still_rot
                      Q N →
                    (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                      (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q e x y) →
                        Q e t →
                          (∀ (x y : X), M x y → (Q x t ↔ Q y t)) →
                            (∀ (x y : X), N x y → (Q x t ↔ Q y t)) → False
```

### [still_contact](ReturnStillCount.lean#L101)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  still_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        still_rot
            Q M →
          (∀ (t : X), Q e t → (∀ (x y : X), M x y → (Q x t ↔ Q y t)) → False) → False
```

### [still_const](ReturnStillCount.lean#L113)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z t : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      t = a ∨ t = b →
        still_rot
            Q M →
          M x y → M y z → Q x t ∧ Q y t ∨ Q x t ∧ Q z t ∨ Q y t ∧ Q z t → ∀ (i j : X), M i j → (Q i t ↔ Q j t)
```

### [still_count](ReturnStillCount.lean#L132)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  still_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        mt_st_dir
            Q f g →
          ∀ (p : X),
            (∀ (x : X),
                Concise.NativeIncidencePlane.Same Q e p x →
                  Concise.NativeIncidencePlane.Same Q f p x →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p x) →
              still_rot
                  Q M →
                (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q e x y) →
                  (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                    still_rot
                        Q N →
                      (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                        (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q e x y) → False
```

## ReturnStillImpossible

### [still_silence](ReturnStillImpossible.lean#L40)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        mt_st_dir
            Q e o →
          mt_st_dir
              Q f g →
            (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → x = e ∨ x = o) →
              ¬¬∃ z,
                    sx_quiet
                        Q e z ∧
                      sx_quiet
                        Q f z
```

### [still_impossible](ReturnStillImpossible.lean#L63)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    ¬rb_still
        Q e
```

### [still_read](ReturnStillImpossible.lean#L132)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    cpx_base
        Q e o M ∧
      ∀ (A : X → X → Prop),
        pmx_map
            Q A →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

### [still_base](ReturnStillImpossible.lean#L136)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M ↔
    cpx_base
      Q e o M
```

## ReturnStillRotation

### [still_compare](ReturnStillRotation.lean#L37)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y u v : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      pmx_map
          Q M →
        M x u →
          M y v → (Concise.NativeIncidencePlane.Same Q a x y ↔ Concise.NativeIncidencePlane.Same Q a u v)
```

### [still_rot](ReturnStillRotation.lean#L72)

Def · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [still_permute](ReturnStillRotation.lean#L80)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      pmx_map
          Q M →
        ∃ U V W,
          U ≠ V ∧
            U ≠ W ∧
              V ≠ W ∧
                ((U = fun x => Q x a) ∨
                    (U = fun x => Q x b) ∨
                      U =
                        sx_quiet
                          Q a) ∧
                  ((V = fun x => Q x a) ∨
                      (V = fun x => Q x b) ∨
                        V =
                          sx_quiet
                            Q a) ∧
                    ((W = fun x => Q x a) ∨
                        (W = fun x => Q x b) ∨
                          W =
                            sx_quiet
                              Q a) ∧
                      ∀ (x y : X),
                        M x y →
                          (Q x a ↔ U y) ∧
                            (Q x b ↔ V y) ∧
                              (sx_quiet
                                  Q a x ↔
                                W y)
```

### [still_square](ReturnStillRotation.lean#L115)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      still_rot
        Q
        (State.Chain
          M M)
```

### [still_mobile](ReturnStillRotation.lean#L149)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b u v : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        M u v →
          ¬Concise.NativeIncidencePlane.Same Q a u v →
            ∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y
```

### [still_exchange](ReturnStillRotation.lean#L168)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      pmx_map
          Q M →
        M a b → M b a → M x y → (¬Q x b → ¬Q y b) ∧ (¬Q x b → ¬Concise.NativeIncidencePlane.Same Q a x y)
```

### [still_product](ReturnStillRotation.lean#L184)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b u t : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      pmx_map
          Q M →
        M a b →
          M b a →
            pmx_map
                Q N →
              N t u →
                N u t →
                  Q t b →
                    ¬Q u b →
                      ∃ G,
                        still_rot
                            Q G ∧
                          ∀ (x y : X), G x y → ¬Concise.NativeIncidencePlane.Same Q a x y
```

## ReturnStillVisit

### [still_split](ReturnStillVisit.lean#L37)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) ∨
          ∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y
```

### [still_join](ReturnStillVisit.lean#L47)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    still_rot
        Q M →
      still_rot
          Q N →
        still_rot
          Q
          (State.Chain
            M N)
```

### [still_distinct](ReturnStillVisit.lean#L98)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          M x y →
            M y z →
              ¬Concise.NativeIncidencePlane.Same Q a x y ∧
                ¬Concise.NativeIncidencePlane.Same Q a x z ∧ ¬Concise.NativeIncidencePlane.Same Q a y z
```

### [still_visit](ReturnStillVisit.lean#L114)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          M x y →
            M y z →
              ∀ (t : X),
                Concise.NativeIncidencePlane.Same Q a x t ∨
                  Concise.NativeIncidencePlane.Same Q a y t ∨ Concise.NativeIncidencePlane.Same Q a z t
```

### [still_correct](ReturnStillVisit.lean#L144)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {a b c : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      still_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q c x y) →
            still_rot
                Q N →
              (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q c x y) →
                ∀ (e : X),
                  ∃ T z,
                    still_rot
                        Q T ∧
                      T e z ∧
                        Concise.NativeIncidencePlane.Same Q a e z ∧ ¬Concise.NativeIncidencePlane.Same Q c e z
```

### [still_fixed](ReturnStillVisit.lean#L162)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  still_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        still_rot
            Q M →
          (∀ (t : X),
              Q e t →
                ∀ (a b : X),
                  mt_st_dir
                      Q a b →
                    t = a ∨ t = b →
                      (∃ T,
                          still_rot
                              Q T ∧
                            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
                        (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) → False) →
            False
```

### [still_free](ReturnStillVisit.lean#L190)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  still_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      (∃ T,
          still_rot
              Q T ∧
            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
        mt_st_dir
            Q e o →
          mt_st_dir
              Q a b →
            mt_st_dir
                Q f g →
              ∀ (p : X),
                (∀ (x : X),
                    Concise.NativeIncidencePlane.Same Q a p x →
                      Concise.NativeIncidencePlane.Same Q f p x →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q p x) →
                  (∀ (T : X → X → Prop),
                      still_rot
                          Q T →
                        (∀ (x y : X), T x y → Concise.NativeIncidencePlane.Same Q a x y) →
                          (∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q f x y) → False) →
                    False
```

### [still_rotation](ReturnStillVisit.lean#L209)

Theorem · Elimination of stationary geometry, Metric calibration and derived asymmetry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b t : X} {D M H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      pmx_map
          Q M →
        M e o →
          M o e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D e t →
                Q o t →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H →
                    H e a →
                      H o b →
                        ∃ T,
                          still_rot
                              Q T ∧
                            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j
```

## ReturnStillWeakBase

### [still_weak](ReturnStillWeakBase.lean#L37)

Def · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [still_weak_axis](ReturnStillWeakBase.lean#L44)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  pj_axis
      Q e o →
    ∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a
```

### [still_weak_project](ReturnStillWeakBase.lean#L51)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y : X} {V : X → X → Prop},
  pj_axis
      Q e o →
    Q x e →
      Q y e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V →
          V x a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              V y b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [still_weak_supply](ReturnStillWeakBase.lean#L64)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    ∃ f D,
      sx_quiet
          Q e f ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D f e ∧
            pj_axis
                Q e o ∧
              (∀ (x : X),
                  Q x e →
                    ∃ a V,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                        V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) ∧
                (∀ (x y u v : X),
                    M x u →
                      M y v →
                        Q x e →
                          Q y e →
                            sx_quiet
                                Q f u →
                              sx_quiet
                                  Q f v →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
                  ∀ (x y : X),
                    sx_quiet
                        Q e x →
                      sx_quiet
                          Q f x →
                        sx_quiet
                            Q e y →
                          sx_quiet
                              Q f y →
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [still_weak_partial](ReturnStillWeakBase.lean#L99)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    ¬∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a
```

### [still_weak_exception](ReturnStillWeakBase.lean#L162)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    e ≠ o ∧
      (¬∃ z, Q e z ∧ Q o z) ∧
        (¬∃ P R,
              sc_pair
                  Q P R ∧
                P e o) ∧
          rb_still
            Q o
```

## ReturnStillWeakRead

### [still_weak_seed](ReturnStillWeakRead.lean#L37)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o →
      cf_seed
          Q e o M ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

### [still_weak_zero](ReturnStillWeakRead.lean#L55)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o →
      (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → x = e ∨ x = o) →
        Q e e →
          pmx_base
            Q e o M
```

### [still_weak_stop](ReturnStillWeakRead.lean#L74)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    rb_still
        Q e →
      ¬Concise.NativeIncidencePlane.Origin Q o ∧
        M e o ∧
          Q e e ∧
            ¬Q o o ∧
              (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → x = e ∨ x = o) ∧
                ¬¬∃ D x, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧ D x o ∧ Q x e
```

### [still_weak_impossible](ReturnStillWeakRead.lean#L134)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, Equivalence of the standalone statements, One common positive probe for each pair of motions, Arithmetic from the standalone input, Selection of both tables at the marked point, Full recovery and paired recording, Meaning of membership, Unconditional existence, Three coordinates over commutative skew scalars, Constructed three-coordinate example and growth, Growing quaternion example

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    ¬rb_still
        Q e
```

### [still_weak_read](ReturnStillWeakRead.lean#L185)

Theorem · Elimination of stationary geometry, Equivalent frame at fixed marks, One common positive probe for each pair of motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  still_weak
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o ∧
      cf_seed
          Q e o M ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

