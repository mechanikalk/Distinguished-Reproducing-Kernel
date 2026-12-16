# Positive readings and recovery on both faces

The [entry point](ReturnReadingCriterion.lean#L39) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnReadingCentre

### [rg_centre](ReturnReadingCentre.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o b k x y z : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P x x → P y z → Q y k → Q z k → ¬Q x k → P o b → b = o
~~~

### [rg_recur](ReturnReadingCentre.lean#L68)

Definition

~~~lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
~~~

### [rg_stop](ReturnReadingCentre.lean#L71)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    rg_recur
        Q M →
      M x x → M e o ∧ Q e e
~~~

### [rg_orbit](ReturnReadingCentre.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      rg_recur
          Q M →
        ∃ G a,
          sc_pair
              Q G G ∧
            G e a ∧ Q e a
~~~

### [rg_from_orbit](ReturnReadingCentre.lean#L95)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    (∃ G a,
        sc_pair
            Q G G ∧
          G e a ∧ Q e a) →
      rg_recur
        Q M
~~~

## ReturnReadingOrigin

### [rg_partial](ReturnReadingOrigin.lean#L35)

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
          (∀ (x : X),
              sx_quiet
                  Q e x →
                sx_quiet
                    Q f x →
                  Concise.NativeIncidencePlane.Origin Q x) →
            ¬∀ (a : X),
                Concise.NativeIncidencePlane.Radial Q e a →
                  ∃ P R,
                    sc_pair
                        Q P R ∧
                      P e a
~~~

### [rg_immobile](ReturnReadingOrigin.lean#L59)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              pj_axis
                  Q e o →
                (∀ (x : X),
                    sx_quiet
                        Q e x →
                      sx_quiet
                          Q f x →
                        Concise.NativeIncidencePlane.Origin Q x) →
                  (¬∃ z, Q e z ∧ Q o z) →
                    rb_still
                        Q e →
                      Concise.NativeIncidencePlane.Origin Q o
~~~

### [rg_mobile](ReturnReadingOrigin.lean#L128)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
          D f e →
            (∀ (a : X),
                Concise.NativeIncidencePlane.Radial Q e a →
                  a = o ∨
                    ∃ P R,
                      sc_pair
                          Q P R ∧
                        P e a) →
              rb_still
                  Q o →
                ¬rb_still
                      Q e →
                  Concise.NativeIncidencePlane.Origin Q o
~~~

### [rg_empty](ReturnReadingOrigin.lean#L168)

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
                (∀ (x : X),
                    sx_quiet
                        Q e x →
                      sx_quiet
                          Q f x →
                        Concise.NativeIncidencePlane.Origin Q x) →
                  Concise.NativeIncidencePlane.Origin Q o
~~~

## ReturnReadingPreserve

### [rg_keep](ReturnReadingPreserve.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [rg_target](ReturnReadingPreserve.lean#L42)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e a : X} {H J : X → X → Prop},
  sc_pair
      Q H J →
    (∀ (z : X),
        (∀ (t w : X),
            Q e t →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  J J t w →
                Q z w) →
          z = a) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          H H e a ∧
        (∀ (z : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a z → z = a) ∧
          ∀ (t w : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                J J t w →
              (Q e t ↔ Q a w)
~~~

### [rg_keep_axis](ReturnReadingPreserve.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  rg_keep
      Q e o D →
    pj_axis
        Q e o ∧
      ∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              sc_pair
                  Q H J ∧
                co_overlap
                    Q D H ∧
                  ∃ x, H e x ∧ H x a
~~~

### [rg_two](ReturnReadingPreserve.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ∃ u v, Q e u ∧ Q e v ∧ ∀ (z : X), Q z u → Q z v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q e z
~~~

### [rg_two_any](ReturnReadingPreserve.lean#L90)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      ∃ u v, Q x u ∧ Q x v ∧ ∀ (z : X), Q z u → Q z v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [rg_exact_row](ReturnReadingPreserve.lean#L109)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x z : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      (∀ (t : X), Q x t → Q z t) → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

## ReturnReadingRecovery

### [rg_seen_again](ReturnReadingRecovery.lean#L37)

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
            ∀ (x : X),
              sx_quiet
                  Q e x →
                sx_quiet
                    Q f x →
                  Concise.NativeIncidencePlane.Origin Q x
~~~

### [rg_saved](ReturnReadingRecovery.lean#L51)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cf_seed
      Q e o M →
    co_stage
        Q e o →
      co_trials
          Q e o D →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              rg_keep
                Q e o D
~~~

## ReturnReadingView

### [rg_turns](ReturnReadingView.lean#L39)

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
        Concise.NativeIncidencePlane.Origin Q o →
          pj_axis
              Q e o →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                (∀ (x : X),
                    sx_quiet
                        Q e x →
                      sx_quiet
                          Q f x →
                        Concise.NativeIncidencePlane.Origin Q x) →
                  ∀ (x : X),
                    ∃ y D,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                        D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
~~~

### [rg_pin](ReturnReadingView.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  co_stage
      Q e o →
    sx_quiet
        Q e f →
      ¬Concise.NativeIncidencePlane.Origin Q f →
        (∀ (x : X),
            sx_quiet
                Q e x →
              sx_quiet
                  Q f x →
                Concise.NativeIncidencePlane.Origin Q x) →
          ∃ u,
            ∀ (z : X),
              sx_quiet
                  Q f z →
                Q z e → z = u
~~~

### [rg_column](ReturnReadingView.lean#L85)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X},
  co_stage
      Q e o →
    sx_quiet
        Q e f →
      ¬Concise.NativeIncidencePlane.Origin Q f →
        (∀ (z : X),
            sx_quiet
                Q f z →
              Q z e → z = u) →
          Concise.NativeIncidencePlane.Radial Q e u ∧
            Q u e ∧
              sx_quiet
                  Q f u ∧
                ∃ w,
                  Q e w ∧
                    ∀ (z : X),
                      sx_quiet
                          Q f z →
                        Q z w → z = e
~~~

### [rg_trials](ReturnReadingView.lean#L107)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {D : X → X → Prop},
  co_stage
      Q e o →
    sx_quiet
        Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        D f e →
          (∀ (z : X),
              sx_quiet
                  Q f z →
                Q z e → z = u) →
            (∀ (a : X),
                Concise.NativeIncidencePlane.Radial Q e a →
                  a = o ∨
                    ∃ H J,
                      sc_pair
                          Q H J ∧
                        co_overlap
                            Q D H ∧
                          ∃ x, H e x ∧ H x a) →
              co_trials
                Q e o D
~~~

## ReturnReadingFrame

### [rdr_base](ReturnReadingFrame.lean#L40)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [rdr_geometry](ReturnReadingFrame.lean#L48)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o ∧
      co_turns
          Q e o ∧
        cf_seed
          Q e o M
~~~

### [rdr_restore](ReturnReadingFrame.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      Concise.NativeIncidencePlane.Origin Q o →
        co_turns
            Q e o →
          rdr_base
            Q e o M
~~~

### [rdr_calibration](ReturnReadingFrame.lean#L71)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    (rg_recur
        Q M ↔
      ∃ G a,
        sc_pair
            Q G G ∧
          G e a ∧ Q e a)
~~~

### [rdr_marked](ReturnReadingFrame.lean#L76)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
        Q e o M ∧
      rg_recur
        Q M ↔
    oc_frame
      Q e o M
~~~

## ReturnReadingGrowth

### [rdr_slide](ReturnReadingGrowth.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    tr_step
        Q e o M →
      M x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [rdr_alternatives](ReturnReadingGrowth.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    (∃ x, Concise.NativeIncidencePlane.Radial Q e x ∧ M x x) ∨
      er_fresh
          Q e M ∧
        ∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

### [rdr_growth](ReturnReadingGrowth.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    (rg_recur
        Q M ↔
      er_fresh
          Q e M ∨
        ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ ¬Q z k ∧ Q w k)
~~~

### [rdr_frozen](ReturnReadingGrowth.lean#L84)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  rdr_base
      Q e o M →
    (¬rg_recur
          Q M ↔
      (∃ x,
          Concise.NativeIncidencePlane.Radial Q e x ∧
            M x x ∧
              ∀ (n : Nat) (y : X),
                gr_path
                    M x n y →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
        ∀ (y z w k : X), M y z → M z w → Q y k → ¬Q z k → Q w k → False)
~~~

## ReturnProdLabCross

### [pl_cycle](ReturnProdLabCross.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z t : X} {G J P : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q P P →
      sc_pair
          Q J J →
        P x y →
          J y z →
            Q x t →
              Q z t →
                (∀ {a b c : X}, P a b → J b c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) ∧
                  ∀ {a b c : X}, J a b → P b c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c
~~~

### [pl_back](ReturnProdLabCross.lean#L58)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H J : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q D D →
      sc_pair
          Q H H →
        sc_pair
            Q J J →
          (∀ {a b c u v : X}, D a b → H b c → H u a → D u v → J c v) →
            (∀ (a b c : X), J a b → J b c → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c) →
              rs_natural
                Q
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  D D)
                H
~~~

### [pl_alternate](ReturnProdLabCross.lean#L81)

Theorem

~~~lean
∀ {X : Type} {Q H T : X → X → Prop},
  sc_pair
      Q H H →
    sc_pair
        Q T T →
      (∀ {a b c u v : X},
          H a u → T a b → T u c → H c v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b v) →
        rs_natural
          Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            T T)
          H
~~~

## ReturnProdLabCases

### [pl_cases](ReturnProdLabCases.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q D D →
      sc_pair
          Q H H →
        (have T :=
            ir_push
              D H;
          have J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z);
          ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) →
          rs_natural
              Q
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                D D)
              H ∨
            ∀ {a b c u v : X},
              H a u →
                ir_push
                    D H a b →
                  ir_push
                      D H u c →
                    H c v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b v
~~~

### [pl_doubled](ReturnProdLabCases.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q D H : X → X → Prop},
  sc_pair
      Q D D →
    rs_natural
        Q
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          (ir_push
            D H)
          (ir_push
            D H))
        H →
      rs_natural
        Q
        (ir_push
          D
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            H H))
        H
~~~

### [pl_tie](ReturnProdLabCases.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q H T : X → X → Prop},
  sc_pair
      Q H H →
    sc_pair
        Q T T →
      rs_natural
          Q T H →
        (∀ {a b c u v : X},
            H a u → T a b → T u c → H c v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b v) →
          ∀ (x y z : X), H x y → H y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

## ReturnProdLabReturn

### [pl_squares](ReturnProdLabReturn.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D G H : X → X → Prop},
  uc_base
      Q e o G →
    sc_pair
        Q D D →
      sc_pair
          Q H H →
        (∀ (A : X → X → Prop),
            sc_pair
                Q A A →
              have T :=
                ir_push
                  D A;
              have J := fun x y => ∃ z, A z x ∧ (T z y ∨ T y z);
              ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) →
          rs_natural
            Q
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              D D)
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
              H H)
~~~

### [pl_return](ReturnProdLabReturn.lean#L66)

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
            have T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b;
            have J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z);
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      ∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            co_overlap
              Q D H)
~~~

## ReturnReadingCriterion

### [rdr_datum](ReturnReadingCriterion.lean#L39)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [rdr_products](ReturnReadingCriterion.lean#L46)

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
            have T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b;
            have J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z);
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      ∀ (D H : X → X → Prop),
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
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t)
~~~

### [rdr_exact](ReturnReadingCriterion.lean#L56)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  rdr_datum
      Q ↔
    oc_datum
      Q
~~~

### [rdr_equation](ReturnReadingCriterion.lean#L64)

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
              have T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b;
              have J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z);
              ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
        ∃ o M,
          rdr_base
              Q e o M ∧
            rg_recur
              Q M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

### [rdr_solution](ReturnReadingCriterion.lean#L79)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  rdr_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

### [rdr_observe](ReturnReadingCriterion.lean#L84)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  rdr_datum
      Q ↔
    (∀ (D H : X → X → Prop),
        sc_pair
            Q D D →
          sc_pair
              Q H H →
            have T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b;
            have J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z);
            ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
      ∃ e o M,
        rdr_base
            Q e o M ∧
          (er_fresh
              Q e M ∨
            ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ ¬Q z k ∧ Q w k)
~~~

## ReturnReadingHistory

### [rdr_ticks](ReturnReadingHistory.lean#L40)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {e o : X} {N P : X → X → Prop} {L : X → X → X → Prop},
  uc_process
      P e o N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (po_flip
            P o)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            L) →
        ∀ (n : Nat),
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
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow P y z) ∧
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    L z a ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    L z b ↔
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow P y z)) ∧
                          ∀ (j : Nat) (z : X),
                            gr_path
                                N o j z →
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K z u ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K z v ↔
                                  j = n + 1) ∧
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      L z a ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      L z b ↔
                                  j = n + 1)
~~~

## ReturnReadingTower

### [rdr_tower](ReturnReadingTower.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  rdr_datum
      Q →
    ∃ e o M D N,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      (rdr_base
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
                            (rdr_base
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e o N ∧
                                rg_recur
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  N) ∧
                              (rdr_base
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
                                                rdr_datum
                                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                      K) ∧
                                                  rdr_datum
                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                        L) ∧
                                                    (∀ (n m : Nat),
                                                        fold_record
                                                          K n
                                                          (fold_record
                                                            L m
                                                            (rdr_datum
                                                                Q ∧
                                                              (rdr_base
                                                                    Q e o M ∧
                                                                  rg_recur
                                                                    Q M) ∧
                                                                (rdr_base
                                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                        K)
                                                                      e o N ∧
                                                                    rg_recur
                                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                                        K)
                                                                      N) ∧
                                                                  (rdr_base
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

## ReturnReadingClosure

### [rdr_record](ReturnReadingClosure.lean#L39)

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
            (rdr_datum
                Q ∧
              rdr_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K) ∧
                rdr_datum
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      L) ∧
                  (rdr_base
                        Q e o M ∧
                      rg_recur
                        Q M) ∧
                    (rdr_base
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e o N ∧
                        rg_recur
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          N) ∧
                      (rdr_base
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
                                              rdr_datum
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

### [rdr_membership](ReturnReadingClosure.lean#L73)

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
      rdr_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      rdr_datum
          Q ∧
        P)
~~~

### [rdr_inhabited](ReturnReadingClosure.lean#L83)

Theorem

~~~lean
∃ X Q e o K L,
  rdr_datum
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

### [rdr_missing](ReturnReadingClosure.lean#L93)

Theorem

~~~lean
∃ X Q e f o i,
  rdr_datum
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

### [rdr_examples](ReturnReadingClosure.lean#L101)

Theorem

~~~lean
∃ X Y K C e f d E F b,
  rdr_datum
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K) ∧
    rdr_datum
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

### [rdr_bad_mark](ReturnReadingClosure.lean#L116)

Theorem

~~~lean
∃ X Q e o a M N,
  rdr_datum
      Q ∧
    rdr_base
        Q e o M ∧
      rg_recur
          Q M ∧
        (∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
          Concise.NativeIncidencePlane.Radial Q e a ∧
            a ≠ e ∧
              rdr_base
                  Q a o N ∧
                (∀ (n : Nat),
                    ∃ z,
                      gr_past
                          Q N o (n + 1) z ∧
                        ¬gr_past
                            Q N o n z) ∧
                  ¬rg_recur
                        Q N ∧
                    (∃ x,
                        Concise.NativeIncidencePlane.Radial Q a x ∧
                          N x x ∧
                            ∀ (n : Nat) (y : X),
                              gr_path
                                  N x n y →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∧
                      ∀ (y z w k : X), N y z → N z w → Q y k → ¬Q z k → Q w k → False
~~~
