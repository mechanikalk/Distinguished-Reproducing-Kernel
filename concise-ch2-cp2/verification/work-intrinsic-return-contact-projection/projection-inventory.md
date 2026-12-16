# Contact turns and the cyclic comparison

The [entry point](ReturnContactDatum.lean#L38) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnPositiveLabMotion

### [pmv_pair](ReturnPositiveLabMotion.lean#L37)

Definition

~~~lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
~~~

### [pmv_of](ReturnPositiveLabMotion.lean#L41)

Theorem

~~~lean
∀ {X : Type} {Q H J : X → X → Prop},
  sc_pair
      Q H J →
    pmv_pair
      Q H J
~~~

### [pmv_swap](ReturnPositiveLabMotion.lean#L44)

Theorem

~~~lean
∀ {X : Type} {Q M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmv_pair
        Q M N →
      pmv_pair
        Q N M
~~~

### [pmv_join](ReturnPositiveLabMotion.lean#L47)

Theorem

~~~lean
∀ {X : Type} {Q M N U V : X → X → Prop},
  pmv_pair
      Q M N →
    pmv_pair
        Q U V →
      pmv_pair
        Q
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          M U)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          N V)
~~~

### [pmv_replace](ReturnPositiveLabMotion.lean#L64)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e a b : X} {U V : X → X → Prop},
  pmv_pair
      Q U V →
    U e a →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
        ∃ H J,
          pmv_pair
              Q H J ∧
            H e b
~~~

### [pmv_cover](ReturnPositiveLabMotion.lean#L75)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X},
  (∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q o x ∨
        ∃ H J,
          pmv_pair
              Q H J ∧
            H e x
~~~

### [pmv_next](ReturnPositiveLabMotion.lean#L85)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmv_pair
        Q M N →
      M x u →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
          N y v → Q x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v
~~~

### [pmv_spread](ReturnPositiveLabMotion.lean#L90)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {y v : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmv_pair
        Q M N →
      M y v →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v ∨
          ∀ (x u : X),
            M x u →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u →
                Concise.NativeIncidencePlane.Radial Q x y
~~~

## ReturnPositiveLabInverse

### [pmv_fixed](ReturnPositiveLabInverse.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x z : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        pmv_pair
            Q M N →
          M e e → M x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [pmv_other](ReturnPositiveLabInverse.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o y v : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        pmv_pair
            Q M N →
          M e e → N y v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v
~~~

### [pmv_return](ReturnPositiveLabInverse.lean#L87)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M N : X → X → Prop},
  (∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a) →
    (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      pmv_pair
          Q M N →
        M a e →
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a
~~~

### [pmv_reflect](ReturnPositiveLabInverse.lean#L111)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        pmv_pair
            Q M N →
          sc_pair
            Q M N
~~~

## ReturnPositiveLabDatum

### [pmv_keep](ReturnPositiveLabDatum.lean#L37)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [pmv_axis](ReturnPositiveLabDatum.lean#L41)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  pmv_keep
      Q e o D →
    ∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J,
            pmv_pair
                Q H J ∧
              H e a
~~~

### [pmv_keep_of](ReturnPositiveLabDatum.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  rg_keep
      Q e o D →
    pmv_keep
      Q e o D
~~~

### [pmv_turn](ReturnPositiveLabDatum.lean#L61)

Definition

~~~lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
~~~

### [pmv_turn_of](ReturnPositiveLabDatum.lean#L68)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    D x y →
      pmv_turn
        Q D x y
~~~

### [pmv_live](ReturnPositiveLabDatum.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D : X → X → Prop},
  pmv_turn
      Q D x y →
    ¬Concise.NativeIncidencePlane.Origin Q y → ¬Concise.NativeIncidencePlane.Origin Q x
~~~

### [pmv_bridge](ReturnPositiveLabDatum.lean#L93)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              pmv_pair
                  Q H J ∧
                H e a) →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        pmv_turn
            Q D x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D
~~~

### [cpx_reflect](ReturnPositiveLabDatum.lean#L114)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sx_quiet
          Q e f →
        pmv_turn
            Q D f e →
          pmv_keep
              Q e o D →
            (∀ (V : X → X → Prop) (a b : X),
                pmv_turn
                    Q V a b →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V) ∧
              rg_keep
                Q e o D
~~~

## ReturnContactQuiet

### [cpx_quiet](ReturnContactQuiet.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sx_quiet
          Q e f →
        ¬Concise.NativeIncidencePlane.Origin Q f →
          (∀ (x y : X),
              Q x e →
                Q y e →
                  Concise.NativeIncidencePlane.Same Q f x y →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
            sx_quiet
                Q e x →
              sx_quiet
                  Q f x →
                sx_quiet
                    Q e y →
                  sx_quiet
                      Q f y →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

### [cpx_fixed](ReturnContactQuiet.lean#L51)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          ¬Concise.NativeIncidencePlane.Origin Q f →
            (∀ (x y : X),
                Q x e →
                  Q y e →
                    Concise.NativeIncidencePlane.Same Q f x y →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
              (∀ (a : X),
                  Concise.NativeIncidencePlane.Radial Q e a →
                    ∃ P R,
                      sc_pair
                          Q P R ∧
                        P e a) →
                ¬¬rb_still
                      Q e
~~~

## ReturnContactStill

### [cpx_exclude](ReturnContactStill.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M e o →
          M o e →
            (∀ (x : X),
                Q x e →
                  ∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
              (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → x = e ∨ x = o) →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
                  D f e →
                    (∀ (i : X),
                        Concise.NativeIncidencePlane.Same Q e e i →
                          Concise.NativeIncidencePlane.Same Q f e i → i = e) →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H → H x o → Q x e → False
~~~

### [cpx_immobile](ReturnContactStill.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x : X),
            Q x e →
              ∃ a D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                pj_axis
                    Q e o →
                  (∀ (x y : X),
                      Q x e →
                        Q y e →
                          Concise.NativeIncidencePlane.Same Q f x y →
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                    (¬∃ z, Q e z ∧ Q o z) →
                      rb_still
                          Q e →
                        Concise.NativeIncidencePlane.Origin Q o
~~~

## ReturnContactOmission

### [cpx_partial](ReturnContactOmission.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              (∀ (x y : X),
                  Q x e →
                    Q y e →
                      Concise.NativeIncidencePlane.Same Q f x y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                ¬∀ (a : X),
                    Concise.NativeIncidencePlane.Radial Q e a →
                      ∃ P R,
                        sc_pair
                            Q P R ∧
                          P e a
~~~

## ReturnContactVisible

### [cpx_empty](ReturnContactVisible.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              pj_axis
                  Q e o →
                (∀ (x y : X),
                    Q x e →
                      Q y e →
                        Concise.NativeIncidencePlane.Same Q f x y →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                  Concise.NativeIncidencePlane.Origin Q o
~~~

### [cpx_visible](ReturnContactVisible.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              pj_axis
                  Q e o →
                (∀ (x y : X),
                    Q x e →
                      Q y e →
                        Concise.NativeIncidencePlane.Same Q f x y →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                  sx_quiet
                      Q e x →
                    sx_quiet
                        Q f x →
                      Concise.NativeIncidencePlane.Origin Q x
~~~

## ReturnProjectedTurn

### [cpx_project](ReturnProjectedTurn.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop},
  pmv_keep
      Q e o D →
    (∀ (x : X),
        Q x e →
          ∃ V,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
              ∀ (y : X),
                Q y e →
                  Concise.NativeIncidencePlane.Same Q f x y →
                    ∃ b, V y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
      (∀ (x : X),
          Q x e →
            ∃ a V,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) ∧
        ∀ (x y : X),
          Q x e →
            Q y e →
              Concise.NativeIncidencePlane.Same Q f x y →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

### [cpx_turn](ReturnProjectedTurn.lean#L63)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cf_seed
      Q e o M →
    co_stage
        Q e o →
      co_trials
          Q e o D →
        ¬Concise.NativeIncidencePlane.Origin Q f →
          sx_quiet
              Q e f →
            (∀ (x : X),
                Q x e →
                  ∃ a V,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                      V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
              ∀ (x : X),
                Q x e →
                  ∃ V,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                      ∀ (y : X),
                        Q y e →
                          Concise.NativeIncidencePlane.Same Q f x y →
                            ∃ b,
                              V y b ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

## ReturnContactBase

### [cpx_base](ReturnContactBase.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [cpx_read](ReturnContactBase.lean#L44)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rdr_base
      Q e o M
~~~

### [cpx_restore](ReturnContactBase.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    cpx_base
      Q e o M
~~~

### [cpx_base_iff](ReturnContactBase.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M ↔
    rdr_base
      Q e o M
~~~

### [cpx_marked](ReturnContactBase.lean#L77)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
        Q e o M ∧
      rg_recur
        Q M ↔
    oc_frame
      Q e o M
~~~

## ReturnPhaseLabCycle

### [phl_cycle](ReturnPhaseLabCycle.lean#L37)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
~~~

### [phl_centre](ReturnPhaseLabCycle.lean#L42)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    phl_cycle
        Q e f i →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScalarCentre
        Q e f i
~~~

### [phl_normal](ReturnPhaseLabCycle.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e i →
      ¬Concise.NativeIncidencePlane.Origin Q i →
        phl_cycle
            Q e f i →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
              Q e f x y
~~~

### [phl_iff](ReturnPhaseLabCycle.lean#L70)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      i ≠ j →
        (phl_cycle
            Q e f i ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f)
~~~

## ReturnPhaseLabChart

### [phl_nonreal](ReturnPhaseLabChart.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e a o →
      Concise.NativeIncidencePlane.Times Q e f i i a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j → i ≠ j
~~~

### [phl_test](ReturnPhaseLabChart.lean#L45)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E I O : Y},
  uc_base
      Q e o G →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                ∀ {n r : Y},
                  Concise.NativeIncidencePlane.Plus R E I E n O →
                    Concise.NativeIncidencePlane.Times R E I r r n →
                      (rs_test
                          Q ↔
                        phl_cycle
                          R E I r)
~~~

### [phl_chart](ReturnPhaseLabChart.lean#L58)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
        Q e o M ∧
      rg_recur
        Q M →
    ∃ D N Y R F E I O n r s,
      sc_pair
          Q D D ∧
        uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F ∧
            (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) ∧
              F e E ∧
                F o O ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                      Concise.NativeIncidencePlane.Plus R E I E n O ∧
                        Concise.NativeIncidencePlane.Times R E I r r n ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I r
                              s ∧
                            r ≠ s ∧
                              (rdr_datum
                                    Q ↔
                                  phl_cycle
                                    R E I r) ∧
                                (phl_cycle
                                      R E I r →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxialPhase
                                      R E I O r) ∧
                                  ∀ (K L : X → X → X → Prop),
                                    rf_solution
                                        Q e K L ↔
                                      phl_cycle
                                          R E I r ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e
                                              true) ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e
                                              false)
~~~

## ReturnPhaseLabRead

### [phl_read](ReturnPhaseLabRead.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
~~~

### [phl_contact](ReturnPhaseLabRead.lean#L43)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G J P : X → X → Prop},
  uc_process
      Q e o G →
    sc_pair
        Q P J →
      phl_read
        Q e P
~~~

### [phl_paths](ReturnPhaseLabRead.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e x y : X} {A B T V : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
          sc_pair
              Q A B →
            sc_pair
                Q T V →
              ∀ {r t : Y},
                F x r →
                  F y t →
                    A e x →
                      T e y →
                        (∃ u v,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                T A e u ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                  A T e v ∧
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                            R E I r t
~~~

### [phl_scalar](ReturnPhaseLabRead.lean#L79)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {G J P : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O : Y},
  uc_base
      Q e o G →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                sc_pair
                    Q P J →
                  ∀ {r : Y},
                    F i r →
                      P e i →
                        phl_read
                            Q e P →
                          phl_cycle
                            R E I r
~~~

### [phl_raw](ReturnPhaseLabRead.lean#L104)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o i j : X} {G J P : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q P J →
      P e i →
        J j e →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j →
            (uc_process
                Q e o G ↔
              phl_read
                Q e P)
~~~

## ReturnPhaseLabPair

### [phl_witness](ReturnPhaseLabPair.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ∃ P J i j,
      sc_pair
          Q P J ∧
        P e i ∧ J j e ∧ ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j
~~~

### [phl_pair](ReturnPhaseLabPair.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o G →
        (sc_pair
            Q H J ↔
          sc_pair
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H J)
~~~

### [phl_preserved](ReturnPhaseLabPair.lean#L91)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G P : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o G →
        (phl_read
            Q e P ↔
          phl_read
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e P)
~~~

## ReturnPhaseLabDatum

### [phl_motion](ReturnPhaseLabDatum.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
        Q e o M ∧
      rg_recur
        Q M →
    ∃ P J i j,
      sc_pair
          Q P J ∧
        P e i ∧ J j e ∧ ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j
~~~

### [phl_marked](ReturnPhaseLabDatum.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o i j : X} {M J P : X → X → Prop},
  rdr_base
        Q e o M ∧
      rg_recur
        Q M →
    sc_pair
        Q P J →
      P e i →
        J j e →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j →
            (rdr_datum
                Q ↔
              phl_read
                Q e P)
~~~

### [phl_datum](ReturnPhaseLabDatum.lean#L59)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  rdr_datum
      Q ↔
    ∃ e o M,
      rdr_base
          Q e o M ∧
        rg_recur
            Q M ∧
          ∃ P J i j,
            sc_pair
                Q P J ∧
              P e i ∧
                J j e ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j ∧
                    ∀ (A B : X → X → Prop),
                      sc_pair
                          Q A B →
                        have T :=
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse B) P;
                        ∃ u v,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              T A e u ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                A T e v ∧
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
~~~

### [phl_equation](ReturnPhaseLabDatum.lean#L75)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e o i j : X} {M J P : X → X → Prop}
  {L : X → X → X → Prop},
  rdr_base
        Q e o M ∧
      rg_recur
        Q M →
    sc_pair
        Q P J →
      P e i →
        J j e →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j →
            (rf_solution
                Q e K L ↔
              phl_read
                  Q e P ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false))
~~~

## ReturnContactCycle

### [cpx_pairs](ReturnContactCycle.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (∀ (A B : X → X → Prop),
        pmv_pair
            Q A B →
          sc_pair
            Q A B) ∧
      ∃ t, Q e t
~~~

### [cpx_witness](ReturnContactCycle.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      ∃ P J i j t,
        pmv_pair
            Q P J ∧
          P e i ∧ J j e ∧ Q i t ∧ ¬Q j t
~~~

### [cpx_compare](ReturnContactCycle.lean#L58)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M J P : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q P J →
      (phl_read
          Q e P ↔
        ∀ (A B : X → X → Prop),
          pmv_pair
              Q A B →
            have T := fun x y => ∃ z, B z x ∧ P z y;
            ∃ u v t,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  T A e u ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    A T e v ∧
                  Q u t ∧ Q v t)
~~~

### [cpx_cycle](ReturnContactCycle.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o i j t : X} {M J P : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      pmv_pair
          Q P J →
        P e i →
          J j e →
            Q i t →
              ¬Q j t →
                (rdr_datum
                    Q ↔
                  ∀ (A B : X → X → Prop),
                    pmv_pair
                        Q A B →
                      have T := fun x y => ∃ z, B z x ∧ P z y;
                      ∃ u v t,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                            T A e u ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              A T e v ∧
                            Q u t ∧ Q v t)
~~~

## ReturnContactDatum

### [cpx_datum](ReturnContactDatum.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [cpx_exact](ReturnContactDatum.lean#L45)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cpx_datum
      Q ↔
    rdr_datum
      Q
~~~

### [cpx_solution](ReturnContactDatum.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cpx_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

### [cpx_equation](ReturnContactDatum.lean#L58)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (cpx_datum
          Q ∧
        ∃ o M,
          cpx_base
              Q e o M ∧
            rg_recur
              Q M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

## ReturnContactTower

### [cpx_tower](ReturnContactTower.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cpx_datum
      Q →
    ∃ e o M D N,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      (cpx_base
            Q e o M ∧
          rg_recur
            Q M) ∧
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
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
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
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                              (po_flip
                                P o)
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                L) ∧
                            (cpx_base
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e o N ∧
                                rg_recur
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  N) ∧
                              (cpx_base
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      L)
                                    e o
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                      (po_neg
                                        P o)
                                      N) ∧
                                  rg_recur
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      L)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                      (po_neg
                                        P o)
                                      N)) ∧
                                (∀ (x : X),
                                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                        K x x) ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      L e e ∧
                                    (∀ (x y z : X),
                                        N x y →
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              e x z →
                                            Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              y z) ∧
                                      (∀ (x y z : X),
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                              (po_neg
                                                P o)
                                              N x y →
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                                (po_neg
                                                  P o)
                                                N y z →
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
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
                                                        po_neg
                                                            P o v b ∧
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
                                                cpx_datum
                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                      K) ∧
                                                  cpx_datum
                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                        L) ∧
                                                    (∀ (n m : Nat),
                                                        fold_record
                                                          K n
                                                          (fold_record
                                                            L m
                                                            (cpx_datum
                                                                Q ∧
                                                              (cpx_base
                                                                    Q e o M ∧
                                                                  rg_recur
                                                                    Q M) ∧
                                                                (cpx_base
                                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                        K)
                                                                      e o N ∧
                                                                    rg_recur
                                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                        K)
                                                                      N) ∧
                                                                  (cpx_base
                                                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                          L)
                                                                        e o
                                                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                                                          (po_neg
                                                                            P o)
                                                                          N) ∧
                                                                      rg_recur
                                                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                          L)
                                                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                                                          (po_neg
                                                                            P o)
                                                                          N)) ∧
                                                                    rf_solution
                                                                      Q e K L))) ∧
                                                      ∃ Y R G E F, Exists ⋯
~~~

## ReturnContactClosure

### [cpx_record](ReturnContactClosure.lean#L38)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∃ o M D N,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      ∀ (n m : Nat),
        fold_record
          K n
          (fold_record
            L m
            (cpx_datum
                Q ∧
              cpx_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K) ∧
                cpx_datum
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      L) ∧
                  (cpx_base
                        Q e o M ∧
                      rg_recur
                        Q M) ∧
                    (cpx_base
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e o N ∧
                        rg_recur
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          N) ∧
                      (cpx_base
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              L)
                            e o
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              (po_neg
                                P o)
                              N) ∧
                          rg_recur
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              L)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              (po_neg
                                P o)
                              N)) ∧
                        sc_pair
                            Q D D ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                                (po_flip
                                  P o)
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  L) ∧
                              Concise.NativeIncidencePlane.Origin Q o ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
                                    Q o ∧
                                  po_map
                                      Q o ∧
                                    rf_solution
                                        Q e K L ∧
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
                                                      po_neg
                                                          P o v b ∧
                                                        (∀ (z : X),
                                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                    K z u ∧
                                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                    K z v ↔
                                                                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                  P y z) ∧
                                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                    L z a ∧
                                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                    L z b ↔
                                                                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                  P y z)) ∧
                                                          ∀ (j : Nat), ⋯) ∧
                                        (∀ (x : X),
                                            (∃ A B,
                                                rf_solution
                                                  Q x A B) ↔
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                                                  Q x ∧
                                                L x x o) ∧
                                          (∀ (Y : Type) (R : Y → Y → Prop),
                                              cpx_datum
                                                  R ↔
                                                ∃ E A,
                                                  rf_solution
                                                    R E A
                                                    (cs_face_other
                                                      A)) ∧
                                            ∀ (j k : Nat) (T : Prop),
                                              fold_record
                                                  K j
                                                  (fold_record
                                                    L k T) ↔
                                                T))
~~~

### [cpx_membership](ReturnContactClosure.lean#L72)

Theorem

~~~lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  ((∀ (e : X) (K L : X → X → X → Prop),
        rf_solution
            Q e K L →
          fold_record
            K n
            (fold_record
              L m P)) ↔
      cpx_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      cpx_datum
          Q ∧
        P)
~~~

### [cpx_inhabited](ReturnContactClosure.lean#L82)

Theorem

~~~lean
∃ X Q e o K L,
  cpx_datum
      Q ∧
    rf_solution
        Q e K L ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        (∀ (x : X),
            (∃ A B,
                rf_solution
                  Q x A B) ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                  Q x ∧
                L x x o) ∧
          ∀ (P : Prop) (n m : Nat),
            fold_record
                K n
                (fold_record
                  L m P) ↔
              P
~~~
