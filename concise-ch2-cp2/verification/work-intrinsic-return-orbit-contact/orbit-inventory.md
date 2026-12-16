# Orbit contacts and recovery on both faces

The [entry point](ReturnOrbitCriteria.lean#L39) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnProbeOrbit

### [pc_involution](ReturnProbeOrbit.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M G : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q G G →
      G e a → Q e a → ∀ (x y z : X), G x y → G y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [pc_static](ReturnProbeOrbit.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ((∃ G a,
        sc_pair
            Q G G ∧
          G e a ∧ Q e a) ↔
      Q e e ∨
        po_flip
          Q o e e)
~~~

### [pc_translate](ReturnProbeOrbit.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    (po_flip
        Q o e e ↔
      ∀ (x y z : X),
        M x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z)
~~~

### [pc_probe](ReturnProbeOrbit.lean#L81)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cf_seed
      Q e o M →
    sx_quiet
        Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        D f e →
          ((∃ G a,
              sc_pair
                  Q G G ∧
                G e a ∧ Q e a) ↔
            ∃ u v t, M f u ∧ M u v ∧ Concise.NativeIncidencePlane.Radial Q f t ∧ Q f t ∧ Q v t)
~~~

### [pc_period](ReturnProbeOrbit.lean#L115)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
        e ≠ o →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ((∃ G a,
                    sc_pair
                        Q G G ∧
                      G e a ∧ Q e a) ↔
                  ∃ u v t, M f u ∧ M u v ∧ Concise.NativeIncidencePlane.Radial Q f t ∧ Q f t ∧ Q v t)
~~~

## ReturnProbeEligible

### [pc_any](ReturnProbeEligible.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ∀ (x : X),
      (∃ G a,
          sc_pair
              Q G G ∧
            G x a ∧ Q x a) ↔
        po_unit_row
          Q x
~~~

### [pc_eligible](ReturnProbeEligible.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ∀ (x : X),
      (∃ K L,
          rf_solution
            Q x K L) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
            Q x ∧
          ∃ G a,
            sc_pair
                Q G G ∧
              G x a ∧ Q x a
~~~

### [pc_orbit](ReturnProbeEligible.lean#L77)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x : X},
  cf_datum
      Q →
    (∃ G a,
        sc_pair
            Q G G ∧
          G x a ∧ Q x a) →
      ∀ (y : X),
        (∃ G b,
            sc_pair
                Q G G ∧
              G y b ∧ Q y b) ↔
          ∃ D, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧ D x y
~~~

### [pc_frame](ReturnProbeEligible.lean#L87)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ∀ (x : X),
      (∃ o M,
          cf_frame
            Q x o M) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
            Q x ∧
          ∃ G a,
            sc_pair
                Q G G ∧
              G x a ∧ Q x a
~~~

## ReturnProbeLine

### [pc_sides](ReturnProbeLine.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      (∃ G a,
          sc_pair
              Q G G ∧
            G e a ∧ Q e a) →
        (Q e e ∧
            ∀ (x : X),
              ¬po_flip
                  Q o x x) ∨
          po_flip
              Q o e e ∧
            ∀ (x : X), ¬Q x x
~~~

### [pc_pair](ReturnProbeLine.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M U V : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      (∃ G a,
          sc_pair
              Q G G ∧
            G e a ∧ Q e a) →
        (∃ G b,
            sc_pair
                Q G G ∧
              G a b ∧ Q a b) →
          sc_pair
              Q U V →
            U e a →
              sc_pair
                Q U U
~~~

### [pc_line](ReturnProbeLine.lean#L91)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e a →
      ((∃ G b,
          sc_pair
              Q G G ∧
            G a b ∧ Q a b) ↔
        ∃ U,
          sc_pair
              Q U U ∧
            U e a)
~~~

## ReturnProbeSeparation

### [pc_reach](ReturnProbeSeparation.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ∀ (y : X),
      ∃ x,
        (∃ G a,
            sc_pair
                Q G G ∧
              G x a ∧ Q x a) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
~~~

### [pc_all](ReturnProbeSeparation.lean#L49)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ((∀ (x : X),
        (∃ G a,
            sc_pair
                Q G G ∧
              G x a ∧ Q x a) →
          ∃ K L,
            rf_solution
              Q x K L) ↔
      ∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y)
~~~

### [pc_gap](ReturnProbeSeparation.lean#L63)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y : X},
  cf_datum
      Q →
    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y →
      x ≠ y →
        ∃ t,
          (∃ G a,
              sc_pair
                  Q G G ∧
                G t a ∧ Q t a) ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                  Q t ∧
              ¬∃ K L,
                  rf_solution
                    Q t K L
~~~

### [pc_duplicate](ReturnProbeSeparation.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ∃ Y R t,
      cf_datum
          R ∧
        (∃ G a,
            sc_pair
                R G G ∧
              G t a ∧ R t a) ∧
          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                R t ∧
            ¬∃ K L,
                rf_solution
                  R t K L
~~~

## ReturnOrbitMatch

### [oc_matches](ReturnOrbitMatch.lean#L39)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → Prop
~~~

### [oc_preimage](ReturnOrbitMatch.lean#L45)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {k v : X} {H J : X → X → Prop},
  sc_pair
      Q H J →
    J v k → ∀ (z : X), (∃ y, H y z ∧ Q y v) ↔ Q z k
~~~

### [oc_target](ReturnOrbitMatch.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e a u v : X} {H J : X → X → Prop},
  Q e u →
    Concise.NativeIncidencePlane.Radial Q e a →
      sc_pair
          Q H J →
        J u v →
          (∀ (z : X),
              (sx_next
                    Q
                    (sx_quiet
                      Q e)
                    z ∧
                  ∃ y, H y z ∧ Q y v) ↔
                z = a) →
            (∀ (x y : X), H e x → H x y → y = a) ∧
              ∃ k,
                J v k ∧
                  sx_next
                      Q
                      (sx_quiet
                        Q e)
                      a ∧
                    Q a k ∧
                      ∀ (z : X),
                        sx_next
                            Q
                            (sx_quiet
                              Q e)
                            z →
                          Q z k → z = a
~~~

### [oc_trials](ReturnOrbitMatch.lean#L77)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o u : X} {D : X → X → Prop},
  Q e u →
    oc_matches
        Q e o u D →
      co_trials
          Q e o D ∧
        ∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            a = o ∨
              ∃ k,
                Q a k ∧
                  ∀ (z : X),
                    sx_next
                        Q
                        (sx_quiet
                          Q e)
                        z →
                      Q z k → z = a
~~~

## ReturnOrbitPin

### [oc_quiet](ReturnOrbitPin.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {f x y : X} {H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q H J →
      H x y →
        sx_quiet
            Q f x →
          sx_quiet
            Q f y
~~~

### [oc_pin](ReturnOrbitPin.lean#L45)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o u : X} {D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    e ≠ o →
      Q e u →
        oc_matches
            Q e o u D →
          sx_next
              Q
              (sx_quiet
                Q e)
              e ∧
            ∀ (z : X),
              sx_next
                  Q
                  (sx_quiet
                    Q e)
                  z →
                Q z u → z = e
~~~

## ReturnOrbitCollapse

### [oc_axes](ReturnOrbitCollapse.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  co_stage
      Q e o →
    co_trials
        Q e o D →
      (∀ (z : X),
          sx_next
              Q
              (sx_quiet
                Q e)
              z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z) ∧
        (∀ {y x : X},
            ¬Concise.NativeIncidencePlane.Origin Q y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y →
                sx_quiet
                    Q y x →
                  sx_quiet
                    Q e x) ∧
          ∀ {x : X},
            ¬Concise.NativeIncidencePlane.Origin Q x →
              sx_quiet
                  Q e x →
                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e x
~~~

### [oc_factor](ReturnOrbitCollapse.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {D M N : X → X → Prop} {S : X → Prop},
  co_stage
      Q e o →
    co_trials
        Q e o D →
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

### [oc_of_trials](ReturnOrbitCollapse.lean#L83)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {D : X → X → Prop},
  co_stage
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      co_trials
          Q e o D →
        sx_quiet
            Q e f →
          D f e →
            Q e u →
              oc_matches
                Q e o u D
~~~

## ReturnLocalWeak

### [lc_touch](ReturnLocalWeak.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e y t : X} {P T : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q x e →
          ∃ a D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x a ∧
                ∃ H J,
                  sc_pair
                      Q H J ∧
                    H e a) →
      sc_pair
          Q P T →
        P e t →
          Q y t →
            ∃ b D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

### [lc_weak](ReturnLocalWeak.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        ∀ (y : X),
          ¬¬∃ b D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

### [lc_orbit](ReturnLocalWeak.lean#L72)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e x y : X},
  (∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        ∃ P R,
          sc_pair
              Q P R ∧
            P e a) →
    (∃ a D,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
        ∃ P R,
          sc_pair
              Q P R ∧
            P x y
~~~

### [lc_reverse](ReturnLocalWeak.lean#L84)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        sx_quiet
            Q x y →
          sx_quiet
            Q y x
~~~

### [lc_along](ReturnLocalWeak.lean#L97)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e k x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
          sx_quiet
              Q k x →
            sx_quiet
              Q k y
~~~

### [lc_common](ReturnLocalWeak.lean#L108)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e f →
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k →
              Q z e →
                sx_quiet
                    Q k z →
                  (∀ (y : X),
                      sx_quiet
                          Q e y →
                        sx_quiet
                            Q k y →
                          False) →
                    False
~~~

## ReturnLocalCover

### [lc_column](ReturnLocalCover.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f k : X} {S : X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ¬¬∃ y D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            ∃ P R,
              sc_pair
                  Q P R ∧
                P e a) →
        (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q e t) →
          sx_quiet
              Q e f →
            (∀ (z : X), S z → Q z k → z = e) →
              (∀ (y : X),
                  sx_quiet
                      Q e y →
                    ¬¬S y) →
                (∀ (y z : X),
                    sx_quiet
                        Q e y →
                      sx_quiet
                          Q y z →
                        ¬¬S z) →
                  ¬¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k
~~~

### [lc_incident](ReturnLocalCover.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o b k : X} {M : X → X → Prop} {S : X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e f →
            (∀ (z : X), S z → Q z k → z = e) →
              (∀ (y z : X),
                  sx_quiet
                      Q e y →
                    sx_quiet
                        Q y z →
                      ¬¬S z) →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e k →
                  Q b e → ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b → False
~~~

### [lc_positive](ReturnLocalCover.lean#L100)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ¬¬∃ y D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e f →
            (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q e t) →
              (∀ (z : X),
                  sx_next
                      Q
                      (sx_quiet
                        Q e)
                      z →
                    Q z k → z = e) →
                False
~~~

### [lc_no_cover](ReturnLocalCover.lean#L137)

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
        (∃ G u,
            sc_pair
                Q G G ∧
              G e u ∧ Q e u) →
          sx_quiet
              Q e f →
            pj_axis
                Q e o →
              (∀ (a : X),
                  Concise.NativeIncidencePlane.Radial Q e a →
                    a = o ∨
                      ∃ k,
                        Q a k ∧
                          ∀ (z : X),
                            sx_next
                                Q
                                (sx_quiet
                                  Q e)
                                z →
                              Q z k → z = a) →
                ¬∀ (a : X),
                    Concise.NativeIncidencePlane.Radial Q e a →
                      ∃ P R,
                        sc_pair
                            Q P R ∧
                          P e a
~~~

## ReturnLocalOrigin

### [lc_stationary](ReturnLocalOrigin.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x : X),
            Q x e →
              ∃ a D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                      Q e o D) →
            (¬∃ z, Q e z ∧ Q o z) →
              rb_still
                  Q e →
                Concise.NativeIncidencePlane.Origin Q o
~~~

### [lc_detect](ReturnLocalOrigin.lean#L88)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a x : X} {D M H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧
                  ∃ H J,
                    sc_pair
                        Q H J ∧
                      H e a) →
        pj_axis
            Q e o →
          Concise.NativeIncidencePlane.Origin Q o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D x a →
                sc_pair
                    Q H J →
                  H e a →
                    ∀ (y : X),
                      (∃ b U,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q U ∧
                            U y b ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) ∨
                        sx_quiet
                          Q x y
~~~

### [lc_transverse](ReturnLocalOrigin.lean#L107)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pj_axis
        Q e o →
      Concise.NativeIncidencePlane.Origin Q o →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              sx_quiet
                Q f e
~~~

### [lc_silent](ReturnLocalOrigin.lean#L124)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      Concise.NativeIncidencePlane.Origin Q o →
        ¬Concise.NativeIncidencePlane.Origin Q f →
          sx_quiet
              Q e f →
            sx_quiet
                Q f e →
              Q e k →
                (∀ (z : X),
                    sx_next
                        Q
                        (sx_quiet
                          Q e)
                        z →
                      Q z k → z = e) →
                  sx_quiet
                      Q f y →
                    sx_quiet
                        Q k y →
                      Concise.NativeIncidencePlane.Origin Q y
~~~

### [lc_turns](ReturnLocalOrigin.lean#L144)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        Concise.NativeIncidencePlane.Origin Q o →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                        Q e o D ∧
                      ∀ (a : X),
                        Concise.NativeIncidencePlane.Radial Q e a →
                          a = o ∨
                            ∃ k,
                              Q a k ∧
                                ∀ (z : X),
                                  sx_next
                                      Q
                                      (sx_quiet
                                        Q e)
                                      z →
                                    Q z k → z = a) →
            e ≠ o ∧
              Concise.NativeIncidencePlane.Origin Q o ∧
                co_turns
                  Q e o
~~~

## ReturnLocalAway

### [aw_fixed](ReturnLocalAway.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  mt_st_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        mt_st_rot
            Q M →
          (∀ (t : X),
              Q e t →
                ∀ (a b : X),
                  mt_st_dir
                      Q a b →
                    t = a ∨ t = b →
                      (∃ T,
                          mt_st_rot
                              Q T ∧
                            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
                        (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) → False) →
            False
~~~

### [aw_free](ReturnLocalAway.lean#L70)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  mt_st_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      (∃ T,
          mt_st_rot
              Q T ∧
            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
        mt_st_dir
            Q e o →
          mt_st_dir
              Q a b →
            mt_st_dir
                Q f g →
              (∀ (x : X),
                  Concise.NativeIncidencePlane.Same Q a e x →
                    Concise.NativeIncidencePlane.Same Q f e x → x = e) →
                (∀ (T : X → X → Prop),
                    mt_st_rot
                        Q T →
                      (∀ (x y : X), T x y → Concise.NativeIncidencePlane.Same Q a x y) →
                        (∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q f x y) → False) →
                  False
~~~

### [aw_change](ReturnLocalAway.lean#L92)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      mt_st_dir
          Q f g →
        (∀ (x : X),
            Concise.NativeIncidencePlane.Same Q e e x → Concise.NativeIncidencePlane.Same Q f e x → x = e) →
          mt_st_rot
              Q M →
            (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q e x y) →
              (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                mt_st_rot
                    Q N →
                  (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                    (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q e x y) →
                      Q e t →
                        (∀ (x y : X), M x y → (Q x t ↔ Q y t)) →
                          (∀ (x y : X), N x y → (Q x t ↔ Q y t)) → False
~~~

### [aw_contact](ReturnLocalAway.lean#L121)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  mt_st_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        mt_st_rot
            Q M →
          (∀ (t : X), Q e t → (∀ (x y : X), M x y → (Q x t ↔ Q y t)) → False) → False
~~~

### [aw_const](ReturnLocalAway.lean#L133)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z t : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      t = a ∨ t = b →
        mt_st_rot
            Q M →
          M x y → M y z → Q x t ∧ Q y t ∨ Q x t ∧ Q z t ∨ Q y t ∧ Q z t → ∀ (i j : X), M i j → (Q i t ↔ Q j t)
~~~

### [aw_count](ReturnLocalAway.lean#L154)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        Q e x →
          ∃ a b,
            mt_st_dir
                Q a b ∧
              (x = a ∨ x = b) ∧
                ∃ T,
                  mt_st_rot
                      Q T ∧
                    ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j) →
      mt_st_dir
          Q e o →
        mt_st_dir
            Q f g →
          (∀ (x : X),
              Concise.NativeIncidencePlane.Same Q e e x → Concise.NativeIncidencePlane.Same Q f e x → x = e) →
            mt_st_rot
                Q M →
              (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q e x y) →
                (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                  mt_st_rot
                      Q N →
                    (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                      (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q e x y) → False
~~~

### [aw_rotation](ReturnLocalAway.lean#L216)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b t : X} {D M H : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M e o →
          M o e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D e t →
                Q o t →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H →
                    H e a →
                      H o b →
                        ∃ T,
                          mt_st_rot
                              Q T ∧
                            ∀ (i j : X), T i j → ¬Concise.NativeIncidencePlane.Same Q a i j
~~~

### [aw_exclude](ReturnLocalAway.lean#L235)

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
                    sx_quiet
                        Q f e →
                      (∀ (z : X),
                          sx_quiet
                              Q f z →
                            Q z e → z = e) →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H → H x o → Q x e → False
~~~

### [aw_back](ReturnLocalAway.lean#L273)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M e o →
          M o e →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                sx_quiet
                    Q e f →
                  (∀ (z : X),
                      sx_quiet
                          Q f z →
                        Q z e → z = e) →
                    sx_quiet
                      Q f e
~~~

### [aw_oneway](ReturnLocalAway.lean#L311)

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
                co_trials
                    Q e o D →
                  (∃ G u,
                      sc_pair
                          Q G G ∧
                        G e u ∧
                          Q e u ∧
                            (e ≠ o →
                              ∀ (z : X),
                                sx_next
                                    Q
                                    (sx_quiet
                                      Q e)
                                    z →
                                  Q z u → z = e)) →
                    (¬∃ z, Q e z ∧ Q o z) →
                      rb_still
                          Q e →
                        Concise.NativeIncidencePlane.Origin Q o
~~~

### [aw_direct](ReturnLocalAway.lean#L367)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          Q x e →
            ∃ a D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) →
        (∃ G u,
            sc_pair
                Q G G ∧
              G e u ∧
                Q e u ∧
                  (e ≠ o →
                    ∀ (z : X),
                      sx_next
                          Q
                          (sx_quiet
                            Q e)
                          z →
                        Q z u → z = e)) →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                        Q e o D ∧
                      ∀ (a : X),
                        Concise.NativeIncidencePlane.Radial Q e a →
                          a = o ∨
                            ∃ k,
                              Q a k ∧
                                ∀ (z : X),
                                  sx_next
                                      Q
                                      (sx_quiet
                                        Q e)
                                      z →
                                    Q z k → z = a) →
            e ≠ o ∧
              Concise.NativeIncidencePlane.Origin Q o ∧
                co_turns
                  Q e o
~~~

## ReturnOrbitContact

### [oc_frame](ReturnOrbitContact.lean#L40)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [oc_source](ReturnOrbitContact.lean#L48)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  oc_frame
      Q e o M →
    e ≠ o ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        co_turns
            Q e o ∧
          cf_seed
            Q e o M
~~~

### [oc_forward](ReturnOrbitContact.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  oc_frame
      Q e o M →
    cf_frame
      Q e o M
~~~

### [oc_backward](ReturnOrbitContact.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    oc_frame
      Q e o M
~~~

### [oc_marked](ReturnOrbitContact.lean#L75)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  oc_frame
      Q e o M ↔
    cf_frame
      Q e o M
~~~

## ReturnSquareCayley

### [sq_three](ReturnSquareCayley.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o d t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidencePlane.Plus Q e f e e d →
        Concise.NativeIncidencePlane.Plus Q e f d e t → ¬Concise.NativeIncidencePlane.Origin Q t
~~~

### [sq_cayley](ReturnSquareCayley.lean#L48)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
      Concise.NativeIncidencePlane.Plus Q e f x y o →
        Concise.NativeIncidencePlane.Plus Q e f e x a →
          Concise.NativeIncidencePlane.Plus Q e f e y b →
            ∃ c,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                  Q e f c ∧
                Concise.NativeIncidencePlane.Times Q e f a c b ∧
                  Concise.NativeIncidencePlane.Times Q e f c a b
~~~

### [sq_difference](ReturnSquareCayley.lean#L72)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b d x y w u v t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f x y o →
      Concise.NativeIncidencePlane.Plus Q e f e x a →
        Concise.NativeIncidencePlane.Plus Q e f e y b →
          Concise.NativeIncidencePlane.Times Q e f a a u →
            Concise.NativeIncidencePlane.Times Q e f b b v →
              Concise.NativeIncidencePlane.Plus Q e f e e d →
                Concise.NativeIncidencePlane.Plus Q e f d d t →
                  Concise.NativeIncidencePlane.Times Q e f t x w →
                    Concise.NativeIncidencePlane.Plus Q e f v w u
~~~

### [sq_sum](ReturnSquareCayley.lean#L102)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a d h i x u t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e x a →
      Concise.NativeIncidencePlane.Times Q e f i x e →
        Concise.NativeIncidencePlane.Plus Q e f x i h →
          Concise.NativeIncidencePlane.Plus Q e f e e d →
            Concise.NativeIncidencePlane.Plus Q e f h d t →
              Concise.NativeIncidencePlane.Times Q e f a a u → Concise.NativeIncidencePlane.Times Q e f t x u
~~~

### [sq_decode](ReturnSquareCayley.lean#L121)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o h i x y t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e t →
      (∀ {c u : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
              Q e f c →
            Concise.NativeIncidencePlane.Times Q e f c c u →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                Q e f t u) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
          Concise.NativeIncidencePlane.Plus Q e f x y o →
            ¬Concise.NativeIncidencePlane.Origin Q x →
              Concise.NativeIncidencePlane.Times Q e f i x e →
                Concise.NativeIncidencePlane.Plus Q e f x i h →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                    Q e f t h
~~~

## ReturnSquareTest

### [sq_skew](ReturnSquareTest.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidencePlane.Radial Q e t →
        (∀ {c u : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                Q e f c →
              Concise.NativeIncidencePlane.Times Q e f c c u →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f t u) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
            Concise.NativeIncidencePlane.Plus Q e f x y o →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                Q e f t x
~~~

### [sq_both](ReturnSquareTest.lean#L76)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      (∀ {c u d v : X},
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
              Q e f c →
            Concise.NativeIncidencePlane.Times Q e f c c u →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                  Q e f d →
                Concise.NativeIncidencePlane.Times Q e f d d v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                    Q e f u v) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x a →
          Concise.NativeIncidencePlane.Plus Q e f x a o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f y b →
              Concise.NativeIncidencePlane.Plus Q e f y b o →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                  Q e f x y
~~~

### [sq_transfer](ReturnSquareTest.lean#L87)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    (∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            rs_natural
              Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                D D)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                H H)) →
      ∀ (D H : Y → Y → Prop),
        sc_pair
            R D D →
          sc_pair
              R H H →
            rs_natural
              R
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                D D)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                H H)
~~~

### [sq_product](ReturnSquareTest.lean#L106)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      ct_axis
          Q e o →
        (∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y) →
          (∀ (D H : X → X → Prop),
              sc_pair
                  Q D D →
                sc_pair
                    Q H H →
                  rs_natural
                    Q
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                      D D)
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                      H H)) →
            ∀ {c u d v : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                  Q e f c →
                Concise.NativeIncidencePlane.Times Q e f c c u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                      Q e f d →
                    Concise.NativeIncidencePlane.Times Q e f d d v →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CommutesAt
                        Q e f u v
~~~

### [sq_units](ReturnSquareTest.lean#L127)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    (∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                D D)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                H H)) →
      uc_process
        Q e o G
~~~

### [sq_test](ReturnSquareTest.lean#L150)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    ((∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                D D)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                H H)) ↔
      ∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q D H)
~~~

## ReturnSquareReturn

### [sq_recurrence](ReturnSquareReturn.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G J : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q J J →
      (∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) →
        ∀ (a b c : X), J a b → J b c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c
~~~

### [sq_cross](ReturnSquareReturn.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q D D →
      sc_pair
          Q H H →
        (have J :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  D H))
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                H D);
          ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) →
          rs_natural
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              D D)
            H
~~~

### [sq_loops](ReturnSquareReturn.lean#L72)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {G : X → X → Prop},
  uc_base
      Q e o G →
    ((∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            have J :=
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    D H))
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  H D);
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      uc_process
        Q e o G)
~~~

### [sq_return](ReturnSquareReturn.lean#L101)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    ((∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            have J :=
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    D H))
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  H D);
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      ∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q D H)
~~~

## ReturnOrbitCriteria

### [oc_datum](ReturnOrbitCriteria.lean#L39)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [oc_products](ReturnOrbitCriteria.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  oc_frame
      Q e o M →
    ((∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            have J := fun x y =>
              ∃ z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    D H z x ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    H D z y;
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      ∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q D H)
~~~

### [oc_exact](ReturnOrbitCriteria.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  oc_datum
      Q ↔
    cf_datum
      Q
~~~

### [oc_equation](ReturnOrbitCriteria.lean#L60)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    ((∀ (D H : X → X → Prop),
          sc_pair
              Q D D →
            sc_pair
                Q H H →
              have J := fun x y =>
                ∃ z,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                      D H z x ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                      H D z y;
              ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
        ∃ o M,
          oc_frame
            Q e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

### [oc_solution](ReturnOrbitCriteria.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  oc_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

## ReturnOrbitBoth

### [oc_both](ReturnOrbitBoth.lean#L40)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {e o : X} {N P : X → X → Prop} {L : X → X → X → Prop},
  uc_process
      P e o N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P e false) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (po_flip
              P o)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              L) ∧
          oc_frame
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e o N ∧
            oc_frame
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  L)
                e o
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  (po_neg
                    P o)
                  N) ∧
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
                    ∀ (x y z : X),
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
                            x z
~~~

### [oc_again](ReturnOrbitBoth.lean#L61)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    oc_datum
        Q ∧
      oc_datum
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K) ∧
        oc_datum
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              L) ∧
          ∃ o M D N,
            have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
            oc_frame
                Q e o M ∧
              sc_pair
                  Q D D ∧
                uc_process
                    P e o N ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                        (po_flip
                          P o)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          L) ∧
                      oc_frame
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e o N ∧
                        oc_frame
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              L)
                            e o
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              (po_neg
                                P o)
                              N) ∧
                          ∀ (n m : Nat),
                            fold_record
                              K n
                              (fold_record
                                L m
                                (oc_frame
                                    Q e o M ∧
                                  oc_frame
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                        K)
                                      e o N ∧
                                    oc_frame
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                          L)
                                        e o
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                          (po_neg
                                            P o)
                                          N) ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
                                          Q o ∧
                                        po_map
                                            Q o ∧
                                          rf_solution
                                            Q e K L))
~~~

## ReturnOrbitResponses

### [oc_tower](ReturnOrbitResponses.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  oc_datum
      Q →
    ∃ e o M D N,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      oc_frame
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
                            oc_frame
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                e o N ∧
                              oc_frame
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    L)
                                  e o
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                    (po_neg
                                      P o)
                                    N) ∧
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
                                              oc_datum
                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                    K) ∧
                                                oc_datum
                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                      L) ∧
                                                  (∀ (n m : Nat),
                                                      fold_record
                                                        K n
                                                        (fold_record
                                                          L m
                                                          (oc_datum
                                                              Q ∧
                                                            oc_frame
                                                                Q e o M ∧
                                                              oc_frame
                                                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                    K)
                                                                  e o N ∧
                                                                oc_frame
                                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                      L)
                                                                    e o
                                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                                                      (po_neg
                                                                        P o)
                                                                      N) ∧
                                                                  rf_solution
                                                                    Q e K L))) ∧
                                                    ∃ Y R G E F O, ⋯
~~~

## ReturnOrbitReference

### [oc_share](ReturnOrbitReference.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x z u : X} {M G : X → X → Prop},
  oc_frame
      Q e o M →
    sc_pair
        Q G G →
      G e u →
        Q e u →
          G x z →
            ((∃ H y,
                sc_pair
                    Q H H ∧
                  H x y ∧ Q x y) ↔
              Q x z)
~~~

### [oc_rigid](ReturnOrbitReference.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u : X} {M G H : X → X → Prop},
  oc_frame
      Q e o M →
    sc_pair
        Q G G →
      G e u →
        Q e u →
          sc_pair
              Q H H →
            H x y →
              Q x y → ∀ (a b c : X), G a b → H a c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b c
~~~

### [oc_select](ReturnOrbitReference.lean#L76)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  oc_datum
      Q →
    ∃ G,
      sc_pair
          Q G G ∧
        (∃ x y, G x y ∧ Q x y) ∧
          (∀ (x y z : X), G x y → G y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∧
            (∀ (H : X → X → Prop) (x y : X),
                sc_pair
                    Q H H →
                  H x y →
                    Q x y →
                      ∀ (a b c : X), G a b → H a c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b c) ∧
              ∀ (x y : X),
                G x y →
                  ((∃ o M,
                        oc_frame
                          Q x o M) ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                          Q x ∧
                        Q x y) ∧
                    ∀ (K L : X → X → X → Prop),
                      rf_solution
                          Q x K L ↔
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                              Q x ∧
                            Q x y) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q x true) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q x false)
~~~

### [oc_names](ReturnOrbitReference.lean#L102)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o u : X} {M G : X → X → Prop},
  oc_datum
      Q →
    oc_frame
        Q e o M →
      sc_pair
          Q G G →
        G e u →
          Q e u →
            ((∀ (x y : X),
                G x y →
                  Q x y →
                    ∃ K L,
                      rf_solution
                        Q x K L) ↔
              ∀ (x y : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y → x = y)
~~~

## ReturnContactDiagonal

### [oc_swap](ReturnContactDiagonal.lean#L40)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
        ∀ (x : X),
          (∃ H y,
              sc_pair
                  Q H H ∧
                H x y ∧ Q x y) ↔
            ∃ H y,
              sc_pair
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) H H ∧
                H x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D x y
~~~

### [oc_transfer](ReturnContactDiagonal.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
    ∀ (x : X),
      (∃ H y,
          sc_pair
              Q H H ∧
            H x y ∧ Q x y) ↔
        ∃ H y,
          sc_pair
              P H H ∧
            H x y ∧ P x y
~~~

### [oc_point](ReturnContactDiagonal.lean#L60)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∃ o,
      Concise.NativeIncidencePlane.Origin Q o ∧
        ∀ (x : X),
          ((∃ H y,
                sc_pair
                    Q H H ∧
                  H x y ∧ Q x y) ↔
              L x x o) ∧
            ((∃ H y,
                  sc_pair
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      H H ∧
                    H x y ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K x y) ↔
                L x x o) ∧
              ((∃ H y,
                    sc_pair
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          L)
                        H H ∧
                      H x y ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          L x y) ↔
                  L x x o) ∧
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      L x x ↔
                    L x x o) ∧
                  ((∃ A B,
                      rf_solution
                        Q x A B) ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                        Q x ∧
                      L x x o)
~~~

## ReturnProbeFreeze

### [oc_freeze](ReturnProbeFreeze.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  mt_process
      Q e o M →
    (∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            have J := fun x y =>
              ∃ z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    D H z x ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    H D z y;
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
      ∃ a N,
        Concise.NativeIncidencePlane.Radial Q e a ∧
          a ≠ e ∧
            (∀ (x y : X), Q x y → Q y x) ∧
              ex_shift
                  Q a o N ∧
                (∀ (x : X),
                    Q x a →
                      ∃ b D,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                          D x b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b) ∧
                  (∃ u f D,
                      Q a u ∧
                        sx_quiet
                            Q a f ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                            D f a ∧
                              oc_matches
                                  Q a o u D ∧
                                ∀ (v : X),
                                  Q a v →
                                    oc_matches
                                      Q a o v D) ∧
                    (∀ (n : Nat),
                        ∃ z,
                          gr_past
                              Q N o (n + 1) z ∧
                            ¬gr_past
                                Q N o n z) ∧
                      (∃ x,
                          Concise.NativeIncidencePlane.Radial Q a x ∧
                            N x x ∧
                              ∀ (n : Nat) (y : X),
                                gr_path
                                    N x n y →
                                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
                        ¬∃ G b,
                            sc_pair
                                Q G G ∧
                              G a b ∧ Q a b
~~~

## ReturnOrbitClosure

### [oc_record](ReturnOrbitClosure.lean#L41)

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
            (oc_datum
                Q ∧
              oc_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K) ∧
                oc_datum
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      L) ∧
                  oc_frame
                      Q e o M ∧
                    oc_frame
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e o N ∧
                      oc_frame
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            L)
                          e o
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                            (po_neg
                              P o)
                            N) ∧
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
                                      (∀ (x : X),
                                          (∃ A B,
                                              rf_solution
                                                Q x A B) ↔
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DistinctAxis
                                                Q x ∧
                                              L x x o) ∧
                                        (∀ (Y : Type) (R : Y → Y → Prop),
                                            oc_datum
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

### [oc_membership](ReturnOrbitClosure.lean#L66)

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
      oc_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      oc_datum
          Q ∧
        P)
~~~

### [oc_inhabited](ReturnOrbitClosure.lean#L76)

Theorem

~~~lean
∃ X Q e o K L,
  oc_datum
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

### [oc_missing](ReturnOrbitClosure.lean#L86)

Theorem

~~~lean
∃ X Q e f o i,
  oc_datum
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

### [oc_examples](ReturnOrbitClosure.lean#L94)

Theorem

~~~lean
∃ X Y K C e f d E F b,
  oc_datum
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K) ∧
    oc_datum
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
