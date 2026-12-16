# Column motion and calibration from a two-step observation

The [entry point](ReturnFrameDatum.lean#L47) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnFrameAlign

### [cf_transfer](ReturnFrameAlign.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o y t : X} {M P T : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
          pj_axis
              Q e o →
            sc_pair
                Q P T →
              P e t →
                Q y t →
                  ∃ b D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

### [cf_no_cover](ReturnFrameAlign.lean#L56)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                      Q e o D) →
            ¬∀ (t : X),
                Concise.NativeIncidencePlane.Radial Q e t →
                  ∃ P R,
                    sc_pair
                        Q P R ∧
                      P e t
~~~

### [cf_exception](ReturnFrameAlign.lean#L73)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  (¬∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ P R,
              sc_pair
                  Q P R ∧
                P e a) →
      e ≠ o ∧
        (¬∃ z, Q e z ∧ Q o z) ∧
          (¬∃ P R,
                sc_pair
                    Q P R ∧
                  P e o) ∧
            rb_still
              Q o
~~~

### [cf_moving](ReturnFrameAlign.lean#L97)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∃ f D,
          sx_quiet
              Q e f ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D f e ∧
                co_trials
                  Q e o D) →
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

### [cf_stationary](ReturnFrameAlign.lean#L140)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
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

### [cf_origin](ReturnFrameAlign.lean#L193)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                      Q e o D) →
            Concise.NativeIncidencePlane.Origin Q o
~~~

### [cf_turns](ReturnFrameAlign.lean#L209)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
          (∃ f D,
              sx_quiet
                  Q e f ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                  D f e ∧
                    co_trials
                      Q e o D) →
            co_turns
              Q e o
~~~

### [cf_align](ReturnFrameAlign.lean#L227)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          ∀ (x y : X),
            M x y →
              Q x e →
                (∃ a D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                      D x a ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                  ∃ b T,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                      T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

### [cf_free](ReturnFrameAlign.lean#L239)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      e ≠ o →
        (∃ f D,
            sx_quiet
                Q e f ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D f e ∧
                  co_trials
                    Q e o D) →
          ¬M e e
~~~

## ReturnFrameMarks

### [cf_retarget](ReturnFrameMarks.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o t : X} {M H J : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sc_pair
          Q H J →
        H e t →
          (∀ (z : X), Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t z → z = t) →
            ∃ b N,
              ex_shift
                Q t b N
~~~

### [cf_covered](ReturnFrameMarks.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x y : X),
          M x y →
            Q x e →
              (∃ a D,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                    D x a ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                ∃ b T,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                    T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          ∀ (x : X),
            ∃ y D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y
~~~

### [cf_marks](ReturnFrameMarks.lean#L83)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x y : X),
          M x y →
            Q x e →
              (∃ a D,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                    D x a ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                ∃ b T,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                    T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) →
        (∃ f D,
            sx_quiet
                Q e f ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D f e ∧
                  co_trials
                    Q e o D) →
          e ≠ o
~~~

## ReturnFrameShift

### [cf_moved](ReturnFrameShift.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
        e ≠ o → ¬M e e
~~~

### [cf_unfrozen](ReturnFrameShift.lean#L49)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o u t : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
        e ≠ o →
          sx_quiet
              Q e t →
            M f u → Q f t → Q u t → ∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x
~~~

### [cf_local](ReturnFrameShift.lean#L90)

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
                ((∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) ↔
                  ∃ u t, M f u ∧ Concise.NativeIncidencePlane.Radial Q f t ∧ Q f t ∧ Q u t)
~~~

## ReturnFrameSquare

### [cf_commute](ReturnFrameSquare.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z u v : X} {D M : X → X → Prop},
  uc_base
      Q e o M →
    sx_quiet
        Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        D f e →
          M x y →
            ir_push
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D) M x z →
              ir_push
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D) M y u →
                M z v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
~~~

### [cf_square](ReturnFrameSquare.lean#L74)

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
                ((∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) ↔
                  ∃ u v,
                    M f u ∧
                      ir_push
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D) M e v ∧
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v)
~~~

## ReturnFrameTransfer

### [cf_walk_transfer](ReturnFrameTransfer.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e a : X} {M : X → X → Prop} {S : X → Prop} {R : X → X → Prop},
  (∀ (x y : X),
      sx_quiet
          R x y ↔
        sx_quiet
          Q x y) →
    (∀ (x : X), Concise.NativeIncidencePlane.Origin R x ↔ Concise.NativeIncidencePlane.Origin Q x) →
      ge_walk
          Q e M S a →
        ∃ B,
          ge_walk
              R e M B a ∧
            ∀ (x : X), B x ↔ S x
~~~

### [cf_flip_bridge](ReturnFrameTransfer.lean#L54)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {o : X} {D : X → X → Prop},
  (∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (po_flip
          Q o)
        (po_flip
          Q o)
        D
~~~

### [cf_flip_trials](ReturnFrameTransfer.lean#L63)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  po_map
      Q o →
    (∀ (x y : X),
        Concise.NativeIncidencePlane.Radial
            (po_flip
              Q o)
            x y ↔
          Concise.NativeIncidencePlane.Radial Q x y) →
      (∀ (x y : X),
          sx_quiet
              (po_flip
                Q o)
              x y ↔
            sx_quiet
              Q x y) →
        (∀ (x : X),
            Concise.NativeIncidencePlane.Origin
                (po_flip
                  Q o)
                x ↔
              Concise.NativeIncidencePlane.Origin Q x) →
          (∀ (H J : X → X → Prop),
              sc_pair
                  (po_flip
                    Q o)
                  H J ↔
                sc_pair
                  Q H J) →
            co_trials
                Q e o D →
              co_trials
                (po_flip
                  Q o)
                e o D
~~~

### [cf_flip_turns](ReturnFrameTransfer.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  (∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o) →
    po_map
        Q o →
      (∀ (x y : X),
          Concise.NativeIncidencePlane.Radial
              (po_flip
                Q o)
              x y ↔
            Concise.NativeIncidencePlane.Radial Q x y) →
        (∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
                (po_flip
                  Q o)
                x y ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y) →
          (∀ (x y : X),
              sx_quiet
                  (po_flip
                    Q o)
                  x y ↔
                sx_quiet
                  Q x y) →
            (∀ (x : X),
                Concise.NativeIncidencePlane.Origin
                    (po_flip
                      Q o)
                    x ↔
                  Concise.NativeIncidencePlane.Origin Q x) →
              (∀ (H J : X → X → Prop),
                  sc_pair
                      (po_flip
                        Q o)
                      H J ↔
                    sc_pair
                      Q H J) →
                co_turns
                    Q e o →
                  co_turns
                    (po_flip
                      Q o)
                    e o
~~~

## ReturnFrameSeed

### [cf_seed](ReturnFrameSeed.lean#L37)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [cf_seed_of](ReturnFrameSeed.lean#L42)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      Concise.NativeIncidencePlane.Origin Q o →
        co_turns
            Q e o →
          cf_seed
            Q e o M
~~~

### [cf_classify](ReturnFrameSeed.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ∀ (x : X), (Concise.NativeIncidencePlane.Origin Q x ↔ x = o) ∧ (x = o ∨ ∃ t, Q x t)
~~~

### [cf_empty](ReturnFrameSeed.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o ∧ ∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o
~~~

## ReturnFrameSpace

### [cf_move](ReturnFrameSpace.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ∀ (x : X), ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q T ∧ T o x
~~~

### [cf_pair](ReturnFrameSpace.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M U V : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q U V →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q U ∧ U o o
~~~

### [cf_live](ReturnFrameSpace.lean#L54)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P o o → P x y → (Concise.NativeIncidencePlane.Origin Q x ↔ Concise.NativeIncidencePlane.Origin Q y)
~~~

### [cf_aligned](ReturnFrameSpace.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P o o → P x y → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
~~~

### [cf_slide_unit](ReturnFrameSpace.lean#L92)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q f →
      sx_quiet
          Q e f →
        ∃ U V,
          sc_pair
              Q U V ∧
            U o o ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  U M o e ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q f
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    U M)
~~~

### [cf_reverse](ReturnFrameSpace.lean#L119)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      sx_quiet
          Q x y →
        sx_quiet
          Q y x
~~~

### [cf_axis_slide](ReturnFrameSpace.lean#L129)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a k : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
        Concise.NativeIncidencePlane.Same Q k o a →
          ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
~~~

### [cf_begin](ReturnFrameSpace.lean#L152)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a k : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      Concise.NativeIncidencePlane.Same Q k o a →
        ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide Q k T ∧ T o a
~~~

### [cf_slides](ReturnFrameSpace.lean#L164)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides Q
~~~

### [cf_spread](ReturnFrameSpace.lean#L173)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P o o →
        P x y →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
            ∀ (a b : X),
              P a b →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
                  Concise.NativeIncidencePlane.Radial Q a x
~~~

### [cf_outside](ReturnFrameSpace.lean#L190)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      ¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y
~~~

### [cf_swap_line](ReturnFrameSpace.lean#L203)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      ¬Concise.NativeIncidencePlane.Origin Q a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a x →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a y
~~~

### [cf_centred](ReturnFrameSpace.lean#L214)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P o o →
        ¬Concise.NativeIncidencePlane.Origin Q a →
          P a b →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b →
              P x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

## ReturnFrameSum

### [cf_four_change](ReturnFrameSum.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          ∀ (x y : X), Concise.NativeIncidencePlane.Same Q b x y ↔ Concise.NativeIncidencePlane.Same Q a x y
~~~

### [cf_four_separate](ReturnFrameSum.lean#L49)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      ¬Concise.NativeIncidencePlane.Origin Q b →
        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates Q a b
~~~

### [cf_four_cross](ReturnFrameSum.lean#L76)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q f →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q e f
~~~

### [cf_four_partner](ReturnFrameSum.lean#L103)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q f →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q e f →
          ¬Concise.NativeIncidencePlane.Origin Q k →
            ∃ l,
              ¬Concise.NativeIncidencePlane.Origin Q l ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing Q k l ∧
                  sx_quiet
                    Q k l
~~~

### [cf_four](ReturnFrameSum.lean#L128)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four Q
~~~

### [cf_addition](ReturnFrameSum.lean#L166)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
      Q o
~~~

### [cf_pull](ReturnFrameSum.lean#L199)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c x y z : X} {M N : X → X → Prop},
  cf_seed
      Q e o N →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
      M o o →
        M x a →
          M y b →
            M z c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z
~~~

### [cf_linear](ReturnFrameSum.lean#L219)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c x y z : X} {M U V : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q U V →
      U x a →
        U y b →
          U z c →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b c
~~~

## ReturnFrameNeg

### [cf_rigid_contact](ReturnFrameNeg.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y z u v t : X} {M P T : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q T →
        P o a →
          T o a →
            P x b →
              T y b → Q x t → Q y t → P z u → T z v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
~~~

### [cf_rigid_pair](ReturnFrameNeg.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P →
      P o o →
        ∃ V,
          sc_pair
            Q P V
~~~

### [cf_neg_symm](ReturnFrameNeg.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_neg
        Q o x y →
      po_neg
        Q o y x
~~~

### [cf_neg_parallel](ReturnFrameNeg.lean#L80)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q
        (po_neg
          Q o) ∧
      po_neg
        Q o o o
~~~

### [cf_neg_partner](ReturnFrameNeg.lean#L95)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ∃ V,
      sc_pair
          Q V
          (po_neg
            Q o) ∧
        ∀ {x y : X}, V x y → V y x
~~~

### [cf_neg_equal](ReturnFrameNeg.lean#L112)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M V : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q V
        (po_neg
          Q o) →
      V x y →
        V y x →
          po_neg
              Q o x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [cf_opposite](ReturnFrameNeg.lean#L133)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
      Q o
~~~

### [cf_translate](ReturnFrameNeg.lean#L142)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a o a ∧
          ∀ (x y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a x y →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

## ReturnFrameRead

### [cf_read](ReturnFrameRead.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      po_neg
          Q o y z →
        (po_flip
            Q o x y ↔
          Q x z)
~~~

### [cf_sym](ReturnFrameRead.lean#L41)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      ∀ (x y : X),
        po_flip
            Q o x y →
          po_flip
            Q o y x
~~~

### [cf_org](ReturnFrameRead.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (Concise.NativeIncidencePlane.Origin
          (po_flip
            Q o)
          x ↔
        Concise.NativeIncidencePlane.Origin Q x)
~~~

### [cf_ray](ReturnFrameRead.lean#L54)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (Concise.NativeIncidencePlane.Radial
          (po_flip
            Q o)
          x y ↔
        Concise.NativeIncidencePlane.Radial Q x y)
~~~

### [cf_rows](ReturnFrameRead.lean#L65)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (po_flip
            Q o)
          x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y)
~~~

### [cf_ali](ReturnFrameRead.lean#L75)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
          (po_flip
            Q o)
          x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y)
~~~

### [cf_radial](ReturnFrameRead.lean#L80)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      Concise.NativeIncidencePlane.Radial Q k x →
        ∃ y,
          po_neg
              Q o x y ∧
            Concise.NativeIncidencePlane.Radial Q k y
~~~

### [cf_same](ReturnFrameRead.lean#L91)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (Concise.NativeIncidencePlane.Same
          (po_flip
            Q o)
          k x y ↔
        Concise.NativeIncidencePlane.Same Q k x y)
~~~

### [cf_quiet](ReturnFrameRead.lean#L101)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k x : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (sx_quiet
          (po_flip
            Q o)
          k x ↔
        sx_quiet
          Q k x)
~~~

## ReturnFrameFlip

### [cf_compare](ReturnFrameFlip.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M U V : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q U V →
      U x u →
        V y v →
          (po_flip
              Q o x y ↔
            po_flip
              Q o u v)
~~~

### [cf_pairs](ReturnFrameFlip.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M U V : X → X → Prop},
  cf_seed
      Q e o M →
    po_map
        Q o →
      (sc_pair
          (po_flip
            Q o)
          U V ↔
        sc_pair
          Q U V)
~~~

### [cf_step](ReturnFrameFlip.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ex_shift
      (po_flip
        Q o)
      e o
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
        (po_neg
          Q o)
        M)
~~~

### [cf_turn_change](ReturnFrameFlip.lean#L86)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      co_turns
        (po_flip
          Q o)
        e o
~~~

### [cf_loop_step](ReturnFrameFlip.lean#L95)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Q e e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          (po_neg
            Q o)
          M x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [cf_loop_base](ReturnFrameFlip.lean#L108)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      Q e e →
        uc_base
          (po_flip
            Q o)
          e o
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            (po_neg
              Q o)
            M)
~~~

## ReturnFrameSign

### [cf_move_turns](ReturnFrameSign.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
    co_turns
        Q e o →
      co_turns
        P e o
~~~

### [cf_move_step](ReturnFrameSign.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
    ex_shift
        Q e o M →
      ex_shift
        P e o M
~~~

### [cf_move_base](ReturnFrameSign.lean#L58)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
    uc_base
        Q e o M →
      uc_base
        P e o M
~~~

### [cf_of_base](ReturnFrameSign.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    cf_seed
      Q e o M
~~~

### [cf_translation](ReturnFrameSign.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y z : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    M x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [cf_calibrated](ReturnFrameSign.lean#L83)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    po_flip
      Q o e e
~~~

### [cf_sign](ReturnFrameSign.lean#L94)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M U : X → X → Prop},
  cf_seed
      Q e o M →
    sc_pair
        Q D U →
      (∀ (x y z : X), D x y → D y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) →
        (∀ {x y : X}, D x y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) ∨
          ∀ {x y : X},
            D x y →
              po_neg
                Q o x y
~~~

## ReturnFramePeriod

### [cf_reflect](ReturnFramePeriod.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    Q e e → M e o ∧ ∀ (x y z : X), M x y → M y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [cf_project](ReturnFramePeriod.lean#L50)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    ¬Concise.NativeIncidencePlane.Origin Q f →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x y →
          Concise.NativeIncidencePlane.Same Q f x y
~~~

### [cf_twice](ReturnFramePeriod.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v t : X} {M : X → X → Prop},
  cf_seed
      Q e o M →
    sx_quiet
        Q e f →
      M f u → M u v → Concise.NativeIncidencePlane.Radial Q f t → Q f t → Q v t → Q e e ∨ Q u t
~~~

### [cf_period](ReturnFramePeriod.lean#L92)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cf_seed
      Q e o M →
    co_turns
        Q e o →
      sx_quiet
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
          D f e →
            ((∃ u v t, M f u ∧ M u v ∧ Concise.NativeIncidencePlane.Radial Q f t ∧ Q f t ∧ Q v t) ↔
              Q e e ∨ ∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x)
~~~

## ReturnFrameDatum

### [cf_frame](ReturnFrameDatum.lean#L39)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [cf_datum](ReturnFrameDatum.lean#L47)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [cf_unmarked](ReturnFrameDatum.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    e ≠ o ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        co_turns
            Q e o ∧
          cf_seed
            Q e o M
~~~

### [cf_cases](ReturnFrameDatum.lean#L65)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    uc_base
        Q e o M ∨
      Q e e ∧
        uc_base
          (po_flip
            Q o)
          e o
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            (po_neg
              Q o)
            M)
~~~

### [cf_frame_of](ReturnFrameDatum.lean#L73)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
        e ≠ o →
          (Q e e ∨ ∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) →
            cf_frame
              Q e o M
~~~

### [cf_plain](ReturnFrameDatum.lean#L82)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    cf_frame
      Q e o M
~~~

### [cf_other](ReturnFrameDatum.lean#L85)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
        (po_flip
          Q o)
        P →
      (∀ (x y : X), P x y → P y x) →
        cf_frame
          P e o
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            (po_neg
              Q o)
            M)
~~~

### [cf_recover](ReturnFrameDatum.lean#L96)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
        ∃ N,
          cf_frame
            Q e o N
~~~

### [cf_marked](ReturnFrameDatum.lean#L115)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  (∃ M,
      cf_frame
        Q e o M) ↔
    (∀ (x y : X), Q x y → Q y x) ∧
      ∃ D M,
        sc_pair
            Q D D ∧
          uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M
~~~

### [cf_exact](ReturnFrameDatum.lean#L129)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q ↔
    uc_datum
      Q
~~~

## ReturnFrameChoice

### [cf_dynamics](ReturnFrameChoice.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    ((∀ (x : X), ¬Q x x) ∧
        uc_base
            Q e o M ∧
          ∀ (x y z : X),
            M x y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∨
      Q e e ∧
        M e o ∧
          (∀ (x y z : X), M x y → M y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z) ∧
            uc_base
                (po_flip
                  Q o)
                e o
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                  (po_neg
                    Q o)
                  M) ∧
              ∀ (x y z : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    (po_neg
                      Q o)
                    M x y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [cf_orientation](ReturnFrameChoice.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  cf_frame
      Q e o M →
    sx_quiet
        Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        D f e →
          ((∀ (x : X), ¬Q x x) ↔
              ∃ u v,
                M f u ∧
                  ir_push
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D) M e v ∧
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v) ∧
            (Q e e ↔ M e o)
~~~

### [cf_normalize](ReturnFrameChoice.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    (∀ (H J : X → X → Prop),
        sc_pair
            Q H H →
          sc_pair
              Q J J →
            co_overlap
              Q H J) →
      ∃ D N,
        sc_pair
            Q D D ∧
          uc_process
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N ∧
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
              ∀ (x y z : X),
                N x y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [cf_equation](ReturnFrameChoice.lean#L83)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    ((∀ (H J : X → X → Prop),
          sc_pair
              Q H H →
            sc_pair
                Q J J →
              co_overlap
                Q H J) ∧
        ∃ o M,
          cf_frame
            Q e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

### [cf_solution](ReturnFrameChoice.lean#L97)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

## ReturnFrameTower

### [cf_fixed](ReturnFrameTower.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cf_frame
      Q e o M →
    (∀ (H J : X → X → Prop),
        sc_pair
            Q H H →
          sc_pair
              Q J J →
            co_overlap
              Q H J) →
      ∃ D N,
        have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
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
                          (∀ (x y : X), (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ L)
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ K) ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS L)
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS K) ∧
                                cf_datum
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K) ∧
                                  cf_datum
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                        L) ∧
                                    (∀ (n m : Nat),
                                        fold_record
                                          K n
                                          (fold_record
                                            L m
                                            (cf_datum
                                              Q))) ∧
                                      ∃ Y R G E F O,
                                        have A :=
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true;
                                        have B :=
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E
                                            false;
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

### [cf_tower](ReturnFrameTower.lean#L105)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  cf_datum
      Q →
    ∃ e o M D N,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      cf_frame
          Q e o M ∧
        sc_pair
            Q D D ∧
          uc_process
              P e o N ∧
            (∀ (x y z : X),
                N x y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x z →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
              have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
              have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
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
                            cf_datum
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K) ∧
                              cf_datum
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    L) ∧
                                (∀ (n m : Nat),
                                    fold_record
                                      K n
                                      (fold_record
                                        L m
                                        (cf_datum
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
                                                  ⋯
~~~

## ReturnFrameRecord

### [cf_membership](ReturnFrameRecord.lean#L38)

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
      cf_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      cf_datum
          Q ∧
        P)
~~~

### [cf_record](ReturnFrameRecord.lean#L48)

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
          (cf_datum
              Q ∧
            cf_datum
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K) ∧
              cf_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    L) ∧
                (∃ o M,
                    cf_frame
                        Q e o M ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
                          Q o ∧
                        po_map
                          Q o) ∧
                  (∀ (Y : Type) (R : Y → Y → Prop),
                      cf_datum
                          R ↔
                        ∃ E A,
                          rf_solution
                            R E A
                            (cs_face_other
                              A)) ∧
                    (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y),
                        (∃ T,
                            cf_frame
                              R E O T) ↔
                          (∀ (x y : Y), R x y → R y x) ∧
                            ∃ D T,
                              sc_pair
                                  R D D ∧
                                uc_base
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit R D) E
                                  O T) ∧
                      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
                          cf_frame
                              R E O T →
                            E ≠ O ∧
                              Concise.NativeIncidencePlane.Origin R O ∧
                                co_turns
                                    R E O ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws
                                      R O ∧
                                    (uc_base
                                        R E O T ∨
                                      R E E ∧
                                        uc_base
                                          (po_flip
                                            R O)
                                          E O
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                            (po_neg
                                              R O)
                                            T))) ∧
                        ∀ (j : Nat) (P : Prop),
                          (fold_record
                                K j P ↔
                              P) ∧
                            (fold_record
                                L j P ↔
                              P)))
~~~

### [cf_inhabited](ReturnFrameRecord.lean#L77)

Theorem

~~~lean
∃ X Q e K L,
  cf_datum
      Q ∧
    rf_solution
        Q e K L ∧
      (∀ (n m : Nat),
          fold_record
            K n
            (fold_record
              L m
              (cf_datum
                Q))) ∧
        ∀ (H : X → X → Prop),
          (∀ (x : X), ∃ y, H x y) →
            (∀ (y : X), ∃ x, H x y) →
              (ir_carry
                  H K K ↔
                ir_carry
                  H L L)
~~~

### [cf_missing](ReturnFrameRecord.lean#L88)

Theorem

~~~lean
∃ X Q e f o i,
  cf_datum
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

### [cf_examples](ReturnFrameRecord.lean#L96)

Theorem

~~~lean
∃ X Y K C e f d E F b,
  cf_datum
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K) ∧
    cf_datum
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

## ReturnFrameRegister

### [cf_register](ReturnFrameRegister.lean#L38)

Theorem

~~~lean
∀ (P : Prop),
  P →
    ∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution
          Q e K L →
        ∀ (n m : Nat),
          fold_record
            K n
            (fold_record
              L m P)
~~~

### [cf_global](ReturnFrameRegister.lean#L46)

Theorem

~~~lean
∀ (P : Prop) (n m : Nat),
  (∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution
          Q e K L →
        fold_record
          K n
          (fold_record
            L m P)) ↔
    P
~~~

### [cf_one_solution](ReturnFrameRegister.lean#L57)

Theorem

~~~lean
∃ X Q e K L,
  cf_datum
      Q ∧
    rf_solution
        Q e K L ∧
      ∀ (P : Prop) (n m : Nat),
        fold_record
            K n
            (fold_record
              L m P) ↔
          P
~~~
