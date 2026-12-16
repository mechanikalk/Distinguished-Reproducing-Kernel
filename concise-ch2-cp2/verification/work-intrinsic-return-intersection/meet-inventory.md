# The reduced return proof

The [entry point](ReturnMeetDatum.lean#L42) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnMeetBase

### [mt_ne](ReturnMeetBase.lean#L35)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ex_shift
      Q e o M →
    ¬M e e → e ≠ o
~~~

### [mt_decide](ReturnMeetBase.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sx_quiet
          Q e f →
        ∀ (y : X),
          (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q y t) ∨
            sx_quiet
              Q e y
~~~

### [mt_intersect](ReturnMeetBase.lean#L47)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      sx_quiet
          Q e f →
        ¬Concise.NativeIncidencePlane.Origin Q k →
          (∀ (t : X),
              Concise.NativeIncidencePlane.Radial Q k t → ¬Concise.NativeIncidencePlane.Radial Q e t) →
            (∀ (t : X),
                Concise.NativeIncidencePlane.Radial Q k t →
                  ∀ (w : X),
                    Concise.NativeIncidencePlane.Radial Q k w →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q t w) →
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

## ReturnMeetPositive

### [mt_pos_common](ReturnMeetPositive.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o k z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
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

### [mt_pos_layer](ReturnMeetPositive.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop} {S : X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q e t) →
            sx_layer
                Q e S →
              S e →
                (∀ (y : X),
                    sx_quiet
                        Q e y →
                      ¬¬S y) ∧
                  ∀ (y z : X),
                    sx_quiet
                        Q e y →
                      sx_quiet
                          Q y z →
                        ¬¬S z
~~~

### [mt_pos_column](ReturnMeetPositive.lean#L87)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f k : X} {S : X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ y D,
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

### [mt_pos_touch](ReturnMeetPositive.lean#L115)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o b k : X} {M : X → X → Prop} {S : X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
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

### [mt_positive](ReturnMeetPositive.lean#L143)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          (∀ (a : X),
              Concise.NativeIncidencePlane.Radial Q e a →
                ∃ P R,
                  sc_pair
                      Q P R ∧
                    P e a) →
            (∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q e t) → False
~~~

## ReturnMeetMove

### [mt_mv_still](ReturnMeetMove.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e y : X},
  (∀ (a : X),
      Concise.NativeIncidencePlane.Radial Q e a →
        ∃ P R,
          sc_pair
              Q P R ∧
            P e a) →
    (∀ (x : X),
        ∃ y D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      rb_still
          Q y →
        rb_still
          Q e
~~~

### [mt_mv_decide](ReturnMeetMove.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            ∀ (k x : X),
              (∃ a, Concise.NativeIncidencePlane.Radial Q k a ∧ Q x a) ∨
                sx_quiet
                  Q k x
~~~

### [mt_mv_pin](ReturnMeetMove.lean#L71)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e b k x z : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ y D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            ∃ P R,
              sc_pair
                  Q P R ∧
                P e a) →
        (∀ (z : X),
            sx_quiet
                Q e z →
              Q z k → z = e) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k b →
            sx_quiet
                Q e x →
              sx_quiet
                  Q e z →
                Q x b → Q z b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [mt_mv_common](ReturnMeetMove.lean#L90)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e b k x z : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ y D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            ∃ P R,
              sc_pair
                  Q P R ∧
                P e a) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k b →
          Q x b → Q z b → Concise.NativeIncidencePlane.Same Q k x z
~~~

### [mt_mv_cross](ReturnMeetMove.lean#L103)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b k x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            (∀ (z : X),
                sx_quiet
                    Q e z →
                  Q z k → z = e) →
              M k y →
                sx_quiet
                    Q k y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k b →
                      Q x a → Q z a → Q x b → Q z b → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [mt_mv_joint](ReturnMeetMove.lean#L139)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            (∀ (z : X),
                sx_quiet
                    Q e z →
                  Q z k → z = e) →
              M k y →
                sx_quiet
                    Q k y →
                  sx_quiet
                      Q e x →
                    sx_quiet
                        Q e z →
                      sx_quiet
                          Q k x →
                        sx_quiet
                            Q k z →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x z
~~~

### [mt_preserved](ReturnMeetMove.lean#L174)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            Q e k →
              (∀ (z : X),
                  sx_quiet
                      Q e z →
                    Q z k → z = e) →
                M k y →
                  sx_quiet
                      Q k y →
                    rb_still
                      Q e
~~~

## ReturnMeetMoveFew

### [mt_mv_few](ReturnMeetMoveFew.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    D x y →
      ex_few
          Q (Q y) →
        ex_few
          Q (Q x)
~~~

### [mt_mv_spin](ReturnMeetMoveFew.lean#L51)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ y D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            ∃ P R,
              sc_pair
                  Q P R ∧
                P e a) →
        rb_still
            Q e →
          ∀ (x : X), ∃ D, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧ D x e
~~~

### [mt_mv_small](ReturnMeetMoveFew.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            (∀ (z : X),
                sx_quiet
                    Q e z →
                  Q z k → z = e) →
              M k y →
                sx_quiet
                    Q k y →
                  rb_still
                      Q e →
                    (∀ (x : X), Q k x → x = e ∨ Q x e) ∧
                      ex_few
                        Q (Q k)
~~~

### [mt_preserved_false](ReturnMeetMoveFew.lean#L95)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial Q e a →
              ∃ P R,
                sc_pair
                    Q P R ∧
                  P e a) →
          sx_quiet
              Q e e →
            Q e k →
              (∀ (z : X),
                  sx_quiet
                      Q e z →
                    Q z k → z = e) →
                M k y →
                  sx_quiet
                      Q k y →
                    False
~~~

## ReturnMeetQuiet

### [mt_share](ReturnMeetQuiet.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        ex_shift
            Q e o M →
          sx_quiet
              Q e e →
            Q e k →
              (∀ (x : X),
                  sx_quiet
                      Q e x →
                    sx_quiet
                        Q k x →
                      False) →
                False
~~~

### [mt_partner](ReturnMeetQuiet.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e k : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        Q e k →
          (∀ (z : X),
              sx_quiet
                  Q e z →
                Q z k → z = e) →
            ∀ (x : X),
              ∃ b,
                Q x b ∧
                  ∀ (z : X),
                    sx_quiet
                        Q x z →
                      Q z b → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x z
~~~

### [mt_pin_axis](ReturnMeetQuiet.lean#L80)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e b x z t : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        (∀ (z : X),
            sx_quiet
                Q x z →
              Q z b → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x z) →
          sx_quiet
              Q x z →
            Concise.NativeIncidencePlane.Radial Q b t →
              Q z t → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x z
~~~

## ReturnMeetTransport

### [mt_keep](ReturnMeetTransport.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b k x y : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
    ¬Concise.NativeIncidencePlane.Origin Q k →
      M a b →
        M x y →
          sx_quiet
              Q k a →
            sx_quiet
                Q k b →
              (sx_quiet
                  Q k x ↔
                sx_quiet
                  Q k y)
~~~

### [mt_transport](ReturnMeetTransport.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a) →
      (∀ (x : X),
          ∃ y D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        ex_shift
            Q e o M →
          sx_quiet
              Q e e →
            Q e k →
              (∀ (z : X),
                  sx_quiet
                      Q e z →
                    Q z k → z = e) →
                M k y →
                  sx_quiet
                    Q k y
~~~

## ReturnMeetException

### [mt_no_cover](ReturnMeetException.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          ¬∀ (a : X),
              Concise.NativeIncidencePlane.Radial Q e a →
                ∃ P R,
                  sc_pair
                      Q P R ∧
                    P e a
~~~

### [mt_exception](ReturnMeetException.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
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

### [mt_moving](ReturnMeetException.lean#L78)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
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

## ReturnMeetStillFrame

### [mt_st_frame](ReturnMeetStillFrame.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∃ t, Q o t) →
          co_turns
              Q e o →
            (¬∃ z, Q e z ∧ Q o z) →
              rb_still
                  Q e →
                (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → x = e ∨ x = o) ∧
                  (∀ (x : X),
                      ∃ D y,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                          D x y ∧ (y = e ∨ y = o)) ∧
                    Q e e ∧
                      ¬Q o e ∧
                        ¬Q o o ∧
                          M e o ∧
                            (∃ t, Q o t) ∧
                              (∀ (x : X),
                                  Q x e ∨
                                    Q x o ∨
                                      sx_quiet
                                        Q e x) ∧
                                (∀ (x y : X),
                                    M x y →
                                      (Q x e ↔
                                        sx_quiet
                                          Q e y)) ∧
                                  ∃ f k,
                                    sx_quiet
                                        Q f e ∧
                                      Q e k ∧
                                        ∀ (x : X),
                                          sx_quiet
                                              Q f x →
                                            Q x k → x = e
~~~

## ReturnMeetStillDir

### [mt_st_dir](ReturnMeetStillDir.lean#L38)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → Prop
~~~

### [mt_st_rot](ReturnMeetStillDir.lean#L45)

Definition

~~~lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
~~~

## ReturnMeetStillAnswers

### [mt_st_quiet](ReturnMeetStillAnswers.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      ¬Q x a →
        ¬Q x b →
          sx_quiet
            Q a x
~~~

### [mt_st_same](ReturnMeetStillAnswers.lean#L43)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      (Q x a ↔ Q y a) → (Q x b ↔ Q y b) → Concise.NativeIncidencePlane.Same Q a x y
~~~

### [mt_st_disjoint](ReturnMeetStillAnswers.lean#L51)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Q x a → Q x b → False
~~~

### [mt_st_both](ReturnMeetStillAnswers.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Q x b → Q y b → Concise.NativeIncidencePlane.Same Q a x y
~~~

### [mt_st_class](ReturnMeetStillAnswers.lean#L60)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      ∀ (u : X),
        ∃ T,
          ((T = fun x => Q x a) ∨
              (T = fun x => Q x b) ∨
                T =
                  sx_quiet
                    Q a) ∧
            ∀ (x : X), Concise.NativeIncidencePlane.Same Q a u x ↔ T x
~~~

### [mt_st_permute](ReturnMeetStillAnswers.lean#L69)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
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
~~~

## ReturnMeetStillCycle

### [mt_st_square](ReturnMeetStillCycle.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
      mt_st_rot
        Q
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          M M)
~~~

### [mt_st_mobile](ReturnMeetStillCycle.lean#L73)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b u v : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        M u v →
          ¬Concise.NativeIncidencePlane.Same Q a u v →
            ∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y
~~~

## ReturnMeetStillExchange

### [mt_st_exchange](ReturnMeetStillExchange.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M a b → M b a → M x y → (¬Q x b → ¬Q y b) ∧ (¬Q x b → ¬Concise.NativeIncidencePlane.Same Q a x y)
~~~

### [mt_st_product](ReturnMeetStillExchange.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b u t : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M a b →
          M b a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N →
              N t u →
                N u t →
                  Q t b →
                    ¬Q u b →
                      ∃ G,
                        mt_st_rot
                            Q G ∧
                          ∀ (x y : X), G x y → ¬Concise.NativeIncidencePlane.Same Q a x y
~~~

### [mt_st_swap](ReturnMeetStillExchange.lean#L75)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q e o →
      (∀ (x : X),
          ∃ D y, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧ D x y ∧ (y = e ∨ y = o)) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
          M e o →
            M o e →
              mt_st_dir
                  Q a b →
                ∃ N, Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q N ∧ N a b ∧ N b a
~~~

## ReturnMeetStillSupply

### [mt_st_bridge](ReturnMeetStillSupply.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {D : X → X → Prop},
  mt_st_dir
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      D e a →
        D o b →
          mt_st_dir
            Q a b
~~~

### [mt_st_supply](ReturnMeetStillSupply.lean#L54)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∃ t, Q o t) →
          co_turns
              Q e o →
            (¬∃ z, Q e z ∧ Q o z) →
              rb_still
                  Q e →
                mt_st_dir
                    Q e o ∧
                  (∀ (x : X), ¬Concise.NativeIncidencePlane.Origin Q x) ∧
                    (∀ (x : X),
                        ∃ a b,
                          mt_st_dir
                              Q a b ∧
                            (x = a ∨ x = b)) ∧
                      ∀ (a b : X),
                        mt_st_dir
                            Q a b →
                          ∃ M,
                            mt_st_rot
                                Q M ∧
                              ∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y
~~~

## ReturnMeetMate

### [mt_mate_reach](ReturnMeetMate.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x u v : X} {T : X → X → Prop},
  mt_st_dir
      Q a b →
    mt_st_rot
        Q T →
      (∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
        T x u → T u v → Q x b ∨ Q u b ∨ Q v b
~~~

### [mt_mate_same](ReturnMeetMate.lean#L54)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a b : X),
        mt_st_dir
            Q a b →
          ∃ T,
            mt_st_rot
                Q T ∧
              ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
      mt_st_dir
          Q a b →
        Concise.NativeIncidencePlane.Same Q a x y → Concise.NativeIncidencePlane.Same Q b x y
~~~

### [mt_mate_loop](ReturnMeetMate.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x w : X},
  (∀ (x y : X), Q x y → Q y x) → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w → Q x x → Q w w
~~~

### [mt_mate_transfer](ReturnMeetMate.lean#L80)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b c w : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a b : X),
        mt_st_dir
            Q a b →
          ∃ T,
            mt_st_rot
                Q T ∧
              ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
      mt_st_dir
          Q a b →
        mt_st_dir
            Q c w →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b w → ∀ (t : X), Q a t → Q c t
~~~

### [mt_mate_unique](ReturnMeetMate.lean#L103)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y z w : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (a b : X),
        mt_st_dir
            Q a b →
          ∃ T,
            mt_st_rot
                Q T ∧
              ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w →
        mt_st_dir
              Q x y ∨
            mt_st_dir
              Q y x →
          mt_st_dir
                Q w z ∨
              mt_st_dir
                Q z w →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
~~~

### [mt_mates](ReturnMeetMate.lean#L122)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ a b,
          mt_st_dir
              Q a b ∧
            (x = a ∨ x = b)) →
      (∀ (a b : X),
          mt_st_dir
              Q a b →
            ∃ T,
              mt_st_rot
                  Q T ∧
                ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
        ∃ pair,
          (∀ (x : X), ∃ y, pair x y) ∧
            (∀ (x y : X), pair x y → pair y x) ∧
              (∀ (x y z : X), pair x y → pair x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
                (∀ (x w y z : X),
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w →
                      pair x y → pair w z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
                  ∀ (x y : X), pair x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

## ReturnMeetColours

### [mt_colours](ReturnMeetColours.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      (Concise.NativeIncidencePlane.Same Q a x y ↔
        (Q x a ↔ Q y a) ∧
          (Q x b ↔ Q y b) ∧
            (sx_quiet
                Q a x ↔
              sx_quiet
                Q a y))
~~~

### [mt_equal](ReturnMeetColours.lean#L52)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      Q x a ∧ Q y a ∨
          Q x b ∧ Q y b ∨
            sx_quiet
                Q a x ∧
              sx_quiet
                Q a y →
        Concise.NativeIncidencePlane.Same Q a x y
~~~

### [mt_shift_neq](ReturnMeetColours.lean#L64)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      (Q x a ↔ Q y b) ∧
          (Q x b ↔
              sx_quiet
                Q a y) ∧
            (sx_quiet
                Q a x ↔
              Q y a) →
        ¬Concise.NativeIncidencePlane.Same Q a x y
~~~

### [mt_split](ReturnMeetColours.lean#L74)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) ∨
          ∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y
~~~

## ReturnMeetCompose

### [mt_join](ReturnMeetCompose.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_rot
        Q M →
      mt_st_rot
          Q N →
        mt_st_rot
          Q
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            M N)
~~~

### [mt_distinct](ReturnMeetCompose.lean#L99)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          M x y →
            M y z →
              ¬Concise.NativeIncidencePlane.Same Q a x y ∧
                ¬Concise.NativeIncidencePlane.Same Q a x z ∧ ¬Concise.NativeIncidencePlane.Same Q a y z
~~~

### [mt_visit](ReturnMeetCompose.lean#L115)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b x y z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          M x y →
            M y z →
              ∀ (t : X),
                Concise.NativeIncidencePlane.Same Q a x t ∨
                  Concise.NativeIncidencePlane.Same Q a y t ∨ Concise.NativeIncidencePlane.Same Q a z t
~~~

## ReturnMeetIndependent

### [mt_some_fixed](ReturnMeetIndependent.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ a b,
          mt_st_dir
              Q a b ∧
            (x = a ∨ x = b)) →
      mt_st_dir
          Q e o →
        mt_st_rot
            Q M →
          (∀ (a b : X),
              mt_st_dir
                  Q a b →
                (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) → False) →
            False
~~~

### [mt_correct](ReturnMeetIndependent.lean#L64)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b c : X} {M N : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q c x y) →
            mt_st_rot
                Q N →
              (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q c x y) →
                ∀ (e : X),
                  ∃ T z,
                    mt_st_rot
                        Q T ∧
                      T e z ∧
                        Concise.NativeIncidencePlane.Same Q a e z ∧ ¬Concise.NativeIncidencePlane.Same Q c e z
~~~

### [mt_free](ReturnMeetIndependent.lean#L85)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ a b,
          mt_st_dir
              Q a b ∧
            (x = a ∨ x = b)) →
      (∀ (a b : X),
          mt_st_dir
              Q a b →
            ∃ T,
              mt_st_rot
                  Q T ∧
                ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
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

## ReturnMeetRoute

### [mt_route](ReturnMeetRoute.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {f a b : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_rot
          Q M →
        (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
          (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
            ∀ (x t : X),
              ∃ T z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q T ∧
                  T x z ∧
                    Concise.NativeIncidencePlane.Same Q a z t ∧ Concise.NativeIncidencePlane.Same Q f x z
~~~

### [mt_restore](ReturnMeetRoute.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
      M x y →
        M u v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y v →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x u
~~~

### [mt_single](ReturnMeetRoute.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f a b x y : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    mt_st_dir
        Q a b →
      mt_st_dir
          Q f g →
        (∀ (x : X),
            Concise.NativeIncidencePlane.Same Q a e x → Concise.NativeIncidencePlane.Same Q f e x → x = e) →
          mt_st_rot
              Q M →
            (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
              (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                mt_st_rot
                    Q N →
                  (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                    (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q a x y) →
                      Concise.NativeIncidencePlane.Same Q a x y →
                        Concise.NativeIncidencePlane.Same Q f x y →
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

## ReturnMeetOdd

### [mt_odd](ReturnMeetOdd.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a b c d f g h i j : X} (pair : X → X → Prop),
  (∀ (x : X), ∃ y, pair x y) →
    (∀ (x y : X), pair x y → pair y x) →
      (∀ (x y z : X), pair x y → pair x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
        (∀ (x w y z : X),
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w →
              pair x y → pair w z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) →
          (∀ (x y : X), pair x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
            (∀ (x : X),
                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x a ∨
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x b ∨
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x c ∨
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x d ∨
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x f ∨
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x g ∨
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x h ∨
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x i ∨
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x j) →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a b ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a d ∧
                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a f ∧
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a g ∧
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a h ∧
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a i ∧
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a j ∧
                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b c ∧
                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b d ∧
                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b f ∧
                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b g ∧
                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b h ∧
                                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b i ∧
                                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b j ∧
                                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c d ∧
                                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c f ∧
                                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c g ∧
                                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c h ∧
                                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c
                                                            i ∧
                                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q c
                                                              j ∧
                                                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q
                                                                d f ∧
                                                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                  Q d g ∧
                                                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                    Q d h ∧
                                                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                      Q d i ∧
                                                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                        Q d j ∧
                                                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                          Q f g ∧
                                                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                            Q f h ∧
                                                                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                              Q f i ∧
                                                                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                Q f j ∧
                                                                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                  Q g h ∧
                                                                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                    Q g i ∧
                                                                                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                      Q g j ∧
                                                                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                        Q h i ∧
                                                                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                          Q h j ∧
                                                                                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                                                          Q i j →
                False
~~~

## ReturnMeetNine

### [mt_separate](ReturnMeetNine.lean#L39)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {a x y w v : X},
  Concise.NativeIncidencePlane.Same Q a x v →
    Concise.NativeIncidencePlane.Same Q a y w →
      ¬Concise.NativeIncidencePlane.Same Q a v w → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

### [mt_nine](ReturnMeetNine.lean#L46)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e f a b : X} {M N : X → X → Prop} {g : X},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (x : X),
        ∃ a b,
          mt_st_dir
              Q a b ∧
            (x = a ∨ x = b)) →
      (∀ (a b : X),
          mt_st_dir
              Q a b →
            ∃ T,
              mt_st_rot
                  Q T ∧
                ∀ (x y : X), T x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
        mt_st_dir
            Q a b →
          mt_st_dir
              Q f g →
            (∀ (x : X),
                Concise.NativeIncidencePlane.Same Q a e x →
                  Concise.NativeIncidencePlane.Same Q f e x → x = e) →
              mt_st_rot
                  Q M →
                (∀ (x y : X), M x y → ¬Concise.NativeIncidencePlane.Same Q a x y) →
                  (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q f x y) →
                    mt_st_rot
                        Q N →
                      (∀ (x y : X), N x y → ¬Concise.NativeIncidencePlane.Same Q f x y) →
                        (∀ (x y : X), N x y → Concise.NativeIncidencePlane.Same Q a x y) → False
~~~

## ReturnMeetStationary

### [mt_not_still](ReturnMeetStationary.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        (∃ t, Q o t) →
          co_turns
              Q e o →
            (¬∃ z, Q e z ∧ Q o z) →
              ¬rb_still
                  Q e
~~~

## ReturnMeetOrigin

### [mt_origin](ReturnMeetOrigin.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          Concise.NativeIncidencePlane.Origin Q o
~~~

### [mt_intersection](ReturnMeetOrigin.lean#L49)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          (∀ (x : X), Concise.NativeIncidencePlane.Origin Q x ↔ x = o) ∧
            ∀ (x y : X), Concise.NativeIncidencePlane.Radial Q x o ∧ Concise.NativeIncidencePlane.Radial Q y o
~~~

### [mt_stage](ReturnMeetOrigin.lean#L62)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          co_stage
            Q e o
~~~

### [mt_initial](ReturnMeetOrigin.lean#L67)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      ¬M e e →
        co_turns
            Q e o →
          ct_axis
            Q e o
~~~

## ReturnMeetProbe

### [mt_every](ReturnMeetProbe.lean#L36)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M N : X → X → Prop},
  co_stage
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      co_trials
          Q e o D →
        sc_pair
            Q M N →
          rs_natural
            Q D M
~~~

### [mt_probes](ReturnMeetProbe.lean#L57)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  co_stage
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      co_trials
          Q e o D →
        sc_turn
          Q D
~~~

## ReturnMeetClean

### [mt_clean](ReturnMeetClean.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) →
        co_turns
            Q e o →
          ∀ (x : X), ¬Q x x
~~~

## ReturnMeetGrowth

### [mt_axis](ReturnMeetGrowth.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_stage
          Q e o →
        Concise.NativeIncidencePlane.Radial Q e x → M x y → Concise.NativeIncidencePlane.Radial Q e y
~~~

### [mt_separated](ReturnMeetGrowth.lean#L53)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o k x y : X},
  co_stage
      Q e o →
    Concise.NativeIncidencePlane.Radial Q e x →
      Concise.NativeIncidencePlane.Radial Q e y → Q x k → Q y k → x = y
~~~

### [mt_gain](ReturnMeetGrowth.lean#L64)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) →
        co_turns
            Q e o →
          Concise.NativeIncidencePlane.Radial Q e x →
            M x y → ∃ z t, (z = y ∨ M y z) ∧ Concise.NativeIncidencePlane.Radial Q e t ∧ Q z t ∧ ¬Q x t
~~~

### [mt_growth](ReturnMeetGrowth.lean#L89)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) →
        co_turns
            Q e o →
          er_fresh
            Q e M
~~~

### [mt_growth_iff](ReturnMeetGrowth.lean#L99)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    ex_shift
        Q e o M →
      co_turns
          Q e o →
        (er_fresh
            Q e M ↔
          ∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x)
~~~

## ReturnMeetDatum

### [mt_process](ReturnMeetDatum.lean#L37)

Definition

~~~lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
~~~

### [mt_datum](ReturnMeetDatum.lean#L42)

Definition

~~~lean
{X : Type} → (X → X → Prop) → Prop
~~~

### [mt_equivalent](ReturnMeetDatum.lean#L47)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  mt_process
      Q e o M ↔
    co_process
      Q e o M
~~~

### [mt_marked](ReturnMeetDatum.lean#L55)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  co_test
      Q e o D M ↔
    (∀ (x y : X), Q x y → Q y x) ∧
      sc_pair
          Q D D ∧
        mt_process
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M
~~~

### [mt_exact](ReturnMeetDatum.lean#L59)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  mt_datum
      Q ↔
    co_datum
      Q
~~~

### [mt_solution](ReturnMeetDatum.lean#L66)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  mt_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
~~~

### [mt_equation](ReturnMeetDatum.lean#L69)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (∃ o D M,
        (∀ (x y : X), Q x y → Q y x) ∧
          sc_pair
              Q D D ∧
            mt_process
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
~~~

### [mt_history](ReturnMeetDatum.lean#L79)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  mt_process
      Q e o M →
    ∀ (x : X),
      (∀ (n m : Nat) (y z : X),
          gr_path
              M x n y →
            gr_path
                M x m z →
              (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z ↔ n = m)) ∧
        ∀ (n : Nat),
          ∃ i y t,
            (i = n + 1 ∨ i = n + 2) ∧
              gr_path
                  M x i y ∧
                Concise.NativeIncidencePlane.Radial Q e t ∧
                  Q y t ∧
                    (∀ (z : X),
                        gr_past
                            Q M x n z →
                          ¬Q z t) ∧
                      ∀ (j : Nat) (z : X),
                        gr_path
                            M x j z →
                          (Q z t ↔ j = i)
~~~

### [mt_unstopped](ReturnMeetDatum.lean#L87)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  mt_process
      Q e o M →
    ∀ (x y : X), M x y → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
~~~

## ReturnMeetTower

### [mt_tower](ReturnMeetTower.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  mt_datum
      Q →
    ∃ e o D M,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
      have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
      sc_pair
          Q D D ∧
        mt_process
            P e o M ∧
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
                        mt_datum
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K) ∧
                          mt_datum
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                L) ∧
                            (∀ (n m : Nat),
                                fold_record
                                  K n
                                  (fold_record
                                    L m
                                    (mt_datum
                                      Q))) ∧
                              ∃ Y R G E F O,
                                have A := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true;
                                have B :=
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E false;
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge P R G ∧
                                  G e E ∧
                                    G o O ∧
                                      (∀ (p q : Y),
                                          Concise.NativeIncidenceDiagram.LocalBook.SameRow R p q → p = q) ∧
                                        (∀ (s : Bool),
                                            ir_carry
                                              G
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e
                                                s)
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E
                                                s)) ∧
                                          ir_carry_ops
                                              G P R e E ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Start
                                                R E F O ∧
                                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners
                                                  A B E F O ∧
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
                                                    A E F O ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource
                                                      A E F O ∧
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IntrinsicChart
                                                        A E F O ∧
                                                      ⋯
~~~

### [mt_record](ReturnMeetTower.lean#L73)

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
          (mt_datum
              Q ∧
            mt_datum
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K) ∧
              mt_datum
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    L) ∧
                (∃ o D M,
                    sc_pair
                        Q D D ∧
                      mt_process
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M ∧
                        ∀ (x y : X),
                          Concise.NativeIncidencePlane.Radial
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) x o ∧
                            Concise.NativeIncidencePlane.Radial
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) y
                              o) ∧
                  (∀ (Y : Type) (R : Y → Y → Prop),
                      mt_datum
                          R ↔
                        ∃ E A,
                          rf_solution
                            R E A
                            (cs_face_other
                              A)) ∧
                    (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
                        mt_process
                            R E O T ↔
                          co_process
                            R E O T) ∧
                      ∀ (j : Nat) (P : Prop),
                        (fold_record
                              K j P ↔
                            P) ∧
                          (fold_record
                              L j P ↔
                            P)))
~~~

## ReturnMeetFreeze

### [mt_base_trials](ReturnMeetFreeze.lean#L37)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  gr_base
      Q e o M →
    co_turns
        Q e o ∧
      ∀ (D : X → X → Prop),
        sc_pair
            Q D D →
          co_trials
            Q e o D
~~~

### [mt_freeze](ReturnMeetFreeze.lean#L63)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  mt_process
      Q e o M →
    ∃ a N,
      Concise.NativeIncidencePlane.Radial Q e a ∧
        a ≠ e ∧
          (∀ (x y : X), Q x y → Q y x) ∧
            ex_shift
                Q a o N ∧
              ¬N a a ∧
                co_turns
                    Q a o ∧
                  (∀ (D : X → X → Prop),
                      sc_pair
                          Q D D →
                        co_trials
                          Q a o D) ∧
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
                        ¬∃ i T,
                            mt_process
                              Q a i T
~~~

## ReturnMeetExamples

### [mt_missing](ReturnMeetExamples.lean#L36)

Theorem

~~~lean
∃ X Q e f o i,
  mt_datum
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

### [mt_examples](ReturnMeetExamples.lean#L43)

Theorem

~~~lean
∃ X Y K C e f d E F b,
  mt_datum
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K) ∧
    mt_datum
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

### [mt_frozen](ReturnMeetExamples.lean#L57)

Theorem

~~~lean
∃ X P e a o M N,
  mt_process
      P e o M ∧
    Concise.NativeIncidencePlane.Radial P e a ∧
      a ≠ e ∧
        ex_shift
            P a o N ∧
          ¬N a a ∧
            co_turns
                P a o ∧
              (∀ (D : X → X → Prop),
                  sc_pair
                      P D D →
                    co_trials
                      P a o D) ∧
                (∀ (n : Nat),
                    ∃ z,
                      gr_past
                          P N o (n + 1) z ∧
                        ¬gr_past
                            P N o n z) ∧
                  (∃ x,
                      Concise.NativeIncidencePlane.Radial P a x ∧
                        N x x ∧
                          ∀ (n : Nat) (y : X),
                            gr_path
                                N x n y →
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow P x y) ∧
                    ¬∃ i T,
                        mt_process
                          P a i T
~~~
