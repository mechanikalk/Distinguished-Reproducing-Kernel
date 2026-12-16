# Unitary actions and the recovery tower

The [entry point](ReturnUnitDatum.lean#L40) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnUnitBase

### [uc_base](ReturnUnitBase.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [uc_stage](ReturnUnitBase.lean#L42)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    co_stage
      Q e o
~~~

### [uc_initial](ReturnUnitBase.lean#L45)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ct_axis
      Q e o
~~~

### [uc_step](ReturnUnitBase.lean#L48)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    tr_step
      Q e o G
~~~

### [uc_angles](ReturnUnitBase.lean#L51)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ∀ (z : X),
      sx_next
          Q
          (sx_quiet
            Q e)
          z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z
~~~

### [uc_away](ReturnUnitBase.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      sx_quiet
          Q e x →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
~~~

### [uc_next](ReturnUnitBase.lean#L66)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
        sx_quiet
            Q y x →
          sx_quiet
            Q e x
~~~

## ReturnUnitChart

### [uc_factor](ReturnUnitChart.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M N G : X → X → Prop} {S : X → Prop},
  uc_base
      Q e o G →
    ∀ {W : (X → X → Prop) → X → X → Prop},
      sc_run
          Q e S W →
        S a →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
              sc_pair
                  Q M N →
                sc_factor
                  Q M (W M)
~~~

### [uc_square](ReturnUnitChart.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    Concise.NativeIncidencePlane.Radial Q e a →
      a = o ∨
        ∃ H J t,
          sc_pair
              Q H J ∧
            H e t ∧ H t a
~~~

### [uc_roots](ReturnUnitChart.lean#L66)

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
              ∀ {a : Y},
                Concise.NativeIncidencePlane.Radial R E a →
                  ∃ t, Concise.NativeIncidencePlane.Times R E I t t a
~~~

### [uc_plane](ReturnUnitChart.lean#L81)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    ∃ Y R G E I O,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∧
        (∀ (p q : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R p q → p = q) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
              Q e ∧
            G e E ∧
              G o O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E
~~~

## ReturnUnitAniso

### [uc_aniso_pair](ReturnUnitAniso.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ {x a y b u v : X},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
          Concise.NativeIncidencePlane.Times Q e f a x u →
            Concise.NativeIncidencePlane.Times Q e f b y v →
              Concise.NativeIncidencePlane.Plus Q e f u v o → x = o ∧ y = o
~~~

## ReturnUnitBracket

### [uc_slide](ReturnUnitBracket.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j u v t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {x a y b : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
          Concise.NativeIncidencePlane.Plus Q e f x a o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
              Concise.NativeIncidencePlane.Plus Q e f y b o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
          Concise.NativeIncidencePlane.Plus Q e f i j o →
            Concise.NativeIncidencePlane.Times Q e f a i u →
              Concise.NativeIncidencePlane.Times Q e f i a v →
                Concise.NativeIncidencePlane.Times Q e f u i t →
                  Concise.NativeIncidencePlane.Times Q e f i v t
~~~

### [uc_bracket](ReturnUnitBracket.lean#L63)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {x a y b : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
          Concise.NativeIncidencePlane.Plus Q e f x a o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
              Concise.NativeIncidencePlane.Plus Q e f y b o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
          Concise.NativeIncidencePlane.Plus Q e f i j o →
            Concise.NativeIncidencePlane.Times Q e f a i u →
              Concise.NativeIncidencePlane.Times Q e f i a v →
                ∃ t,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t ∧
                    Concise.NativeIncidencePlane.Plus Q e f v t u ∧
                      ∀ (x y : X),
                        Concise.NativeIncidencePlane.Times Q e f t i x →
                          Concise.NativeIncidencePlane.Times Q e f i t y →
                            Concise.NativeIncidencePlane.Plus Q e f x y o
~~~

## ReturnUnitRoot

### [uc_root_cases](ReturnUnitRoot.lean#L41)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j t r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {x a y b : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
          Concise.NativeIncidencePlane.Plus Q e f x a o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
              Concise.NativeIncidencePlane.Plus Q e f y b o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
        Concise.NativeIncidencePlane.Plus Q e f i j o →
          ¬Concise.NativeIncidencePlane.Origin Q i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t →
              (∀ (x y : X),
                  Concise.NativeIncidencePlane.Times Q e f t i x →
                    Concise.NativeIncidencePlane.Times Q e f i t y →
                      Concise.NativeIncidencePlane.Plus Q e f x y o) →
                Concise.NativeIncidencePlane.Times Q e f r r t →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f r r ∨ t = o
~~~

## ReturnUnitVanish

### [uc_vanish](ReturnUnitVanish.lean#L41)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j t r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {x a y b : X},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
          Concise.NativeIncidencePlane.Plus Q e f x a o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
              Concise.NativeIncidencePlane.Plus Q e f y b o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f x y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
        Concise.NativeIncidencePlane.Plus Q e f i j o →
          ¬Concise.NativeIncidencePlane.Origin Q i →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f r r →
              (∀ (x y : X),
                  Concise.NativeIncidencePlane.Times Q e f t i x →
                    Concise.NativeIncidencePlane.Times Q e f i t y →
                      Concise.NativeIncidencePlane.Plus Q e f x y o) →
                Concise.NativeIncidencePlane.Times Q e f r r t → t = o
~~~

## ReturnUnitSkew

### [uc_skews](ReturnUnitSkew.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      ct_axis
          Q e o →
        (∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y) →
          (∀ (D M : X → X → Prop),
              sc_pair
                  Q D D →
                sc_pair
                    Q M M →
                  rs_natural
                    Q D M) →
            ∀ {x a y b : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
                Concise.NativeIncidencePlane.Plus Q e f x a o →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
                    Concise.NativeIncidencePlane.Plus Q e f y b o →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                        Q e f x y
~~~

### [uc_abelian](ReturnUnitSkew.lean#L58)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MixedCommute
        Q e f o →
      (∀ {x a y b : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
            Concise.NativeIncidencePlane.Plus Q e f x a o →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
                Concise.NativeIncidencePlane.Plus Q e f y b o →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                    Q e f x y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f
~~~

## ReturnUnitMixed

### [uc_mixed](ReturnUnitMixed.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (t : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t →
          ∃ r, Concise.NativeIncidencePlane.Times Q e f r r t) →
      (∀ {x a y b : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
            Concise.NativeIncidencePlane.Plus Q e f x a o →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
                Concise.NativeIncidencePlane.Plus Q e f y b o →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                    Q e f x y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MixedCommute
          Q e f o
~~~

### [uc_commute](ReturnUnitMixed.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      ct_axis
          Q e o →
        (∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y) →
          (∀ (x : X),
              Concise.NativeIncidencePlane.Radial Q e x →
                ∃ r, Concise.NativeIncidencePlane.Times Q e f r r x) →
            (∀ (D M : X → X → Prop),
                sc_pair
                    Q D D →
                  sc_pair
                      Q M M →
                    rs_natural
                      Q D M) →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f
~~~

## ReturnUnitProcess

### [uc_process](ReturnUnitProcess.lean#L39)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [uc_units](ReturnUnitProcess.lean#L43)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_process
      Q e o G →
    ∀ (D H : X → X → Prop),
      sc_pair
          Q D D →
        sc_pair
            Q H H →
          rs_natural
            Q D H
~~~

### [uc_transfer](ReturnUnitProcess.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    (∀ (D M : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q M M →
            rs_natural
              Q D M) →
      ∀ (D M : Y → Y → Prop),
        sc_pair
            R D D →
          sc_pair
              R M M →
            rs_natural
              R D M
~~~

### [uc_scalar](ReturnUnitProcess.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E I O : Y},
  uc_process
      Q e o G →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a b : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a b → a = b) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I
~~~

### [uc_order](ReturnUnitProcess.lean#L76)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D H J T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ct_axis
        Q e o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        sc_pair
            Q D T →
          sc_pair
              Q H J →
            rs_natural
              Q D H
~~~

### [uc_pull](ReturnUnitProcess.lean#L91)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H J T : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O : Y},
  uc_base
      Q e o G →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F o O →
          (∀ (a c : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R a c → a = c) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I →
                sc_pair
                    Q D T →
                  sc_pair
                      Q H J →
                    rs_natural
                      Q D H
~~~

## ReturnUnitRestore

### [uc_pairs](ReturnUnitRestore.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {D G H J T : X → X → Prop},
  uc_process
      Q e o G →
    sc_pair
        Q D T →
      sc_pair
          Q H J →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            H D x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              D H x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [uc_uniform](ReturnUnitRestore.lean#L48)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {A G : X → X → Prop},
  uc_process
      Q e o G →
    co_trials
        Q e o A →
      Concise.NativeIncidencePlane.Radial Q e a →
        a = o ∨
          ∃ H J S k,
            sc_pair
                Q H J ∧
              ge_walk
                  Q e H S a ∧
                S a ∧
                  Q a k ∧
                    (∀ (z : X), S z → Q z k → z = a) ∧
                      co_overlap
                          Q A H ∧
                        ∀ (D : X → X → Prop),
                          sc_pair
                              Q D D →
                            co_overlap
                              Q D H
~~~

### [uc_trials](ReturnUnitRestore.lean#L65)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G : X → X → Prop},
  uc_process
      Q e o G →
    sc_pair
        Q D D →
      co_trials
        Q e o D
~~~

### [uc_equivalent](ReturnUnitRestore.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_process
      Q e o G ↔
    mt_process
      Q e o G
~~~

### [uc_edges](ReturnUnitRestore.lean#L88)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_process
      Q e o G ↔
    uc_base
        Q e o G ∧
      rs_test
        Q
~~~

### [uc_chart_iff](ReturnUnitRestore.lean#L98)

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
                (rs_test
                    Q ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I)
~~~

### [uc_skew_iff](ReturnUnitRestore.lean#L114)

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
                (rs_test
                    Q ↔
                  ∀ {x a y b : Y},
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I x a →
                      Concise.NativeIncidencePlane.Plus R E I x a O →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E I y b →
                          Concise.NativeIncidencePlane.Plus R E I y b O →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                              R E I x y)
~~~

## ReturnUnitSign

### [uc_sign](ReturnUnitSign.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Times Q e f a a e → a = e ∨ Concise.NativeIncidencePlane.Plus Q e f a e o
~~~

### [uc_sign_commute](ReturnUnitSign.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Times Q e f a a e →
      Concise.NativeIncidencePlane.Radial Q e x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
          Q e f a x
~~~

### [uc_sign_motion](ReturnUnitSign.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ct_axis
        Q e o →
      (∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y) →
        sc_pair
            Q D D →
          (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) →
            sc_pair
                Q H J →
              rs_natural
                Q D H
~~~

## ReturnUnitColumn

### [uc_column](ReturnUnitColumn.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      sc_pair
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) D D
~~~

### [uc_twice](ReturnUnitColumn.lean#L43)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y z : X} {D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      (∀ (x y : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D x y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D y x) →
        D x y →
          D y z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) x z
~~~

### [uc_common](ReturnUnitColumn.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q D H J : X → X → Prop},
  sc_pair
      Q D D →
    (co_overlap
        Q H J ↔
      co_overlap
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H J)
~~~

### [uc_column_line](ReturnUnitColumn.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q D H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
          Q H ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H)
~~~

### [uc_conjugate](ReturnUnitColumn.lean#L72)

Theorem

~~~lean
∀ {X : Type} {Q D H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      sc_pair
          Q H H →
        ∃ J,
          sc_pair
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H J
~~~

### [uc_column_iff](ReturnUnitColumn.lean#L81)

Theorem

~~~lean
∀ {X : Type} {Q D H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      rs_natural
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) D H →
        (sc_pair
            Q H H ↔
          sc_pair
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H H)
~~~

## ReturnUnitCentral

### [uc_push_twice](ReturnUnitCentral.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q D : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    sc_pair
        Q D D →
      (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) →
        ∀ (a c v : Y),
          ir_push
              F D a c →
            ir_push
                F D c v →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow R a v
~~~

### [uc_central](ReturnUnitCentral.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M H J : X → X → Prop},
  uc_base
      Q e o M →
    sc_pair
        Q D D →
      (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) →
        sc_pair
            Q H J →
          rs_natural
            Q D H
~~~

### [uc_same_actions](ReturnUnitCentral.lean#L68)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
        (sc_pair
            Q H H ↔
          sc_pair
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H H)
~~~

### [uc_before](ReturnUnitCentral.lean#L83)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
        ((∀ (H J : X → X → Prop),
            sc_pair
                Q H H →
              sc_pair
                  Q J J →
                co_overlap
                  Q H J) ↔
          uc_process
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M)
~~~

## ReturnUnitLocal

### [uc_local_hit](ReturnUnitLocal.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {y v : X} {D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
      D y v → ∀ (x : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D x y ↔ Q x v
~~~

### [uc_local_line](ReturnUnitLocal.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
        Q D →
      (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) D
~~~

### [uc_local_pair](ReturnUnitLocal.lean#L73)

Theorem

~~~lean
∀ {X : Type} {Q D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
        Q D →
      (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
        (∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D x y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D y x) →
          sc_pair
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) D
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D)
~~~

### [uc_local](ReturnUnitLocal.lean#L85)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
        Q D →
      (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
        (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) →
          uc_base
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
            sc_pair
              Q D D
~~~

## ReturnUnitDatum

### [uc_datum](ReturnUnitDatum.lean#L40)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [uc_marked](ReturnUnitDatum.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ((∀ (H J : X → X → Prop),
          sc_pair
              Q H H →
            sc_pair
                Q J J →
              co_overlap
                Q H J) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
            Q D ∧
          (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
            (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) ∧
              uc_base
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M ↔
      sc_pair
          Q D D ∧
        mt_process
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M)
~~~

### [uc_exact](ReturnUnitDatum.lean#L70)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  uc_datum
      Q ↔
    mt_datum
      Q
~~~

### [uc_solution](ReturnUnitDatum.lean#L78)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  uc_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

### [uc_equation](ReturnUnitDatum.lean#L81)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (∃ o D M,
        (∀ (x y : X), Q x y → Q y x) ∧
          (∀ (H J : X → X → Prop),
              sc_pair
                  Q H H →
                sc_pair
                    Q J J →
                  co_overlap
                    Q H J) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
                Q D ∧
              (∀ (x y z : X), D x y → D x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
                (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) ∧
                  uc_base
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

## ReturnUnitActions

### [uc_bridges](ReturnUnitActions.lean#L39)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {H : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          H) ∧
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            L)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            L)
          H)
~~~

### [uc_exact_action](ReturnUnitActions.lean#L57)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {H : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    (∀ (x : X), ∃ y, H x y) →
      (∀ (y : X), ∃ x, H x y) →
        (ir_carry
              H K K ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧ H e e) ∧
          (ir_carry
              H L L ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧ H e e)
~~~

### [uc_line_fixed](ReturnUnitActions.lean#L67)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {H : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    sc_pair
        Q H H →
      (H e e ↔ ∀ (x y : X), H x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y)
~~~

### [uc_detect](ReturnUnitActions.lean#L84)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {H : X → X → Prop} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    sc_pair
        Q H H →
      (ir_carry
            H K K ↔
          ∀ (x y : X), H x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
        (ir_carry
            H L L ↔
          ∀ (x y : X), H x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y)
~~~

## ReturnUnitTower

### [uc_tower](ReturnUnitTower.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  uc_datum
      Q →
    ∃ e o D M,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
      have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
      sc_pair
          Q D D ∧
        uc_process
            P e o M ∧
          (∀ (H : X → X → Prop),
              sc_pair
                  Q H H ↔
                sc_pair
                  P H H) ∧
            (∀ (H J U V : X → X → Prop) (x y z : X),
                sc_pair
                    P H J →
                  sc_pair
                      P U V →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                        H U x y →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                          U H x z →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow P y z) ∧
              e ≠ o ∧
                (∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o) ∧
                  rf_solution
                      Q e K L ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K) ∧
                      (∀ (x y : X), (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ L)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ K) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS L)
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS K) ∧
                            uc_datum
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K) ∧
                              uc_datum
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    L) ∧
                                (∀ (n m : Nat),
                                    fold_record
                                      K n
                                      (fold_record
                                        L m
                                        (uc_datum
                                          Q))) ∧
                                  ∃ Y R G E F O,
                                    have A :=
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true;
                                    have B :=
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E false;
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge P R G ∧
                                      G e E ∧
                                        G o O ∧
                                          (∀ (p q : Y),
                                              Concise.NativeIncidenceDiagram.LocalBook.SameRow R p q →
                                                p = q) ∧
                                            (∀ (s : Bool),
                                                ir_carry
                                                  G
                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                                                    Q e s)
                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                                                    R E s)) ∧
                                              ir_carry_ops
                                                  G P R e E ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Start
                                                    R E F O ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners
                                                      A B E F O ∧
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
                                                        A E F O ∧
                                                      ⋯
~~~

### [uc_membership](ReturnUnitTower.lean#L79)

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
      uc_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      uc_datum
          Q ∧
        P)
~~~

## ReturnUnitRecord

### [uc_record](ReturnUnitRecord.lean#L40)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∀ (n m : Nat),
      fold_record
        K n
        (fold_record
          L m
          (uc_datum
              Q ∧
            uc_datum
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K) ∧
              uc_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    L) ∧
                (∀ (H : X → X → Prop),
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          H) ∧
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L)
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L)
                          H)) ∧
                  (∀ (H : X → X → Prop),
                      (∀ (x : X), ∃ y, H x y) →
                        (∀ (y : X), ∃ x, H x y) →
                          (ir_carry
                                H K K ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧ H e e) ∧
                            (ir_carry
                                H L L ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H ∧ H e e)) ∧
                    (∀ (Y : Type) (R : Y → Y → Prop),
                        uc_datum
                            R ↔
                          ∃ E A,
                            rf_solution
                              R E A
                              (cs_face_other
                                A)) ∧
                      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
                          uc_process
                              R E O T ↔
                            mt_process
                              R E O T) ∧
                        ∀ (j : Nat) (P : Prop),
                          (fold_record
                                K j P ↔
                              P) ∧
                            (fold_record
                                L j P ↔
                              P)))
~~~

### [uc_inhabited](ReturnUnitRecord.lean#L65)

Theorem

~~~lean
∃ X Q e K L,
  uc_datum
      Q ∧
    rf_solution
        Q e K L ∧
      (∀ (n m : Nat),
          fold_record
            K n
            (fold_record
              L m
              (uc_datum
                Q))) ∧
        ∀ (H : X → X → Prop),
          (∀ (x : X), ∃ y, H x y) →
            (∀ (y : X), ∃ x, H x y) →
              (ir_carry
                  H K K ↔
                ir_carry
                  H L L)
~~~

### [uc_missing](ReturnUnitRecord.lean#L76)

Theorem

~~~lean
∃ X Q e f o i,
  uc_datum
      Q ∧
    rf_law
        Q e o ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Start
          Q e f o ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxialPhase
            Q e f o i ∧
          hr_unbounded
              Q e f ∧
            ¬(hr_hit
                  Q e o ∧
                sd_fixed
                  Q e f o)
~~~

### [uc_examples](ReturnUnitRecord.lean#L84)

Theorem

~~~lean
∃ X Y K C e f d E F b,
  uc_datum
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K) ∧
    uc_datum
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          C) ∧
      rf_solution
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e K
          (cs_face_other
            K) ∧
        rf_solution
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              C)
            E C
            (cs_face_other
              C) ∧
          Concise.NativeIncidencePlane.Plus
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f e e d ∧
            Concise.NativeIncidencePlane.Plus
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  C)
                E F E E b ∧
              ¬bs_open
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    (cs_face_other
                      K)
                    d ∧
                bs_open
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    C)
                  (cs_face_other
                    C)
                  b
~~~
