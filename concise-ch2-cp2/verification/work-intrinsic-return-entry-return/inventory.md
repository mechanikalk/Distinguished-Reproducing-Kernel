# Local declarations

The 139 named theorems and 11 definitions in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnEntryArithmetic

### [ent_origin](ReturnEntryArithmetic.lean#L36)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ∃ D N,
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
        sc_pair
            Q D D ∧
          uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N
```

### [ent_arithmetic](ReturnEntryArithmetic.lean#L46)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q →
    ∃ e o M D N,
      ent_frame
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

## ReturnEntryBase

### [ent_keep](ReturnEntryBase.lean#L38)

Def · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ent_axis](ReturnEntryBase.lean#L42)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {D : X → X → Prop},
  Q e k →
    ent_keep
        Q e o D →
      ∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          a = o ∨
            ∃ H J,
              pmv_pair
                  Q H J ∧
                H e a
```

### [ent_local](ReturnEntryBase.lean#L58)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        pmv_turn
            Q D f e →
          (ent_keep
              Q e o D ↔
            pmv_keep
              Q e o D)
```

### [ent_base](ReturnEntryBase.lean#L86)

Def · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ent_base_iff](ReturnEntryBase.lean#L93)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_base
      Q e o M ↔
    pmx_base
      Q e o M
```

## ReturnEntryChart

### [ent_chart_read](ReturnEntryChart.lean#L38)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
      Concise.NativeIncidencePlane.Radial Q e t →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y x t →
          ent_same
            Q x y e t
```

### [ent_chart](ReturnEntryChart.lean#L54)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y t : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
      (ent_kernel
          Q e x y t ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y x t)
```

## ReturnEntryClosure

### [ent_return](ReturnEntryClosure.lean#L39)

Theorem · Return and exact meaning of membership

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∀ (n m : Nat),
      fold_record
        K n
        (fold_record
          L m
          (ent_datum
              Q ∧
            ent_datum
                (State.Links
                  K) ∧
              ent_datum
                  (State.Links
                    L) ∧
                rf_solution
                    Q e K L ∧
                  rf_solution
                      (State.Links
                        K)
                      e K L ∧
                    rf_solution
                        (State.Links
                          L)
                        e K L ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                          (ent_kernel
                            (State.Links
                              K)
                            e)
                          (ent_kernel
                            Q e) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                            (ent_kernel
                              (State.Links
                                L)
                              e)
                            (ent_kernel
                              Q e) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ L)
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ K) ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS L)
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS K) ∧
                              (∀ (Y : Type) (R : Y → Y → Prop),
                                  ent_datum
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
```

### [ent_reconstruct](ReturnEntryClosure.lean#L58)

Theorem · Two faces and return from the standalone input, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ent_datum
        Q →
      ∃ a,
        po_neg
            Q o e a ∧
          a ≠ e ∧
            have P := fun x y =>
              ent_kernel
                Q e x y a;
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (State.Links
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true))
                P ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                  (State.Links
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false))
                  fun x y =>
                  ent_kernel
                    Q e x y e) ∧
                (∀ (x y t : X),
                    ent_kernel
                        Q e y x t ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing P e x y t) ∧
                  ∀ (K L : X → X → X → Prop),
                    rf_solution
                        Q e K L ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P e true) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P e false)
```

## ReturnEntryCubic

### [ent_cubic](ReturnEntryCubic.lean#L40)

Theorem · Two faces and return from the standalone input, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e o : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidencePlane.Origin Q o →
      ∃ a,
        po_neg
            Q o e a ∧
          a ≠ e ∧
            have B :=
              ent_kernel
                Q e;
            have P := fun x y => B x y a;
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (State.Links
                  K)
                P ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                  (State.Links
                    L)
                  fun x y => B x y e) ∧
                (∀ (x y t : X),
                    B y x t ↔ Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing P e x y t) ∧
                  (∀ (x y z : X),
                      K x y z ↔
                        ∃ t u,
                          B y x t ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus P e e t u ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube P e u z) ∧
                    ∀ (x y z : X),
                      L x y z ↔
                        ∃ t u,
                          B y x t ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus P e e t u ∧
                              ∃ d,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube P e u d ∧
                                  (Concise.NativeIncidencePlane.Origin P d ∧
                                      Concise.NativeIncidencePlane.Origin P z ∨
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse P e d
                                      z)
```

## ReturnEntryDatum

### [ent_datum](ReturnEntryDatum.lean#L37)

Def · Equivalent modular input, Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [ent_mark_return](ReturnEntryDatum.lean#L41)

Theorem · Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    (pmx_datum
        Q ↔
      ∀ (D : X → X → Prop),
        pmv_pair
            Q D D →
          ∀ (y u v : X),
            D e u →
              D y v →
                ent_same
                  Q e y u v)
```

### [ent_iff](ReturnEntryDatum.lean#L58)

Theorem · Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    pmx_datum
      Q
```

### [ent_all](ReturnEntryDatum.lean#L67)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis, Tests in the skew plane models

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {P T : X → X → Prop},
  ent_datum
      Q →
    pmv_pair
        Q P T →
      P x u →
        T y v →
          ent_same
            Q x y u v
```

### [ent_solution](ReturnEntryDatum.lean#L71)

Theorem · Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q ↔
    ∃ e K,
      rf_solution
        Q e K
        (cs_face_other
          K)
```

### [ent_equation](ReturnEntryDatum.lean#L74)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L ↔
    (ent_datum
          Q ∧
        ∃ o M,
          ent_frame
            Q e o M) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree L
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
```

## ReturnEntryDetect

### [ent_facts](ReturnEntryDetect.lean#L37)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o ∧
      e ≠ o ∧
        pj_axis
            Q e o ∧
          ∃ k, Concise.NativeIncidencePlane.Radial Q e k ∧ Q e k
```

### [ent_between](ReturnEntryDetect.lean#L46)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X},
  pj_axis
      Q e o →
    Concise.NativeIncidencePlane.Radial Q e a →
      a ≠ o →
        Concise.NativeIncidencePlane.Radial Q e b →
          b ≠ o →
            ∃ P T,
              sc_pair
                  Q P T ∧
                P a b
```

### [ent_void](ReturnEntryDetect.lean#L53)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q x →
      ∀ (H J : X → X → Prop),
        pmv_pair
            Q H J →
          ¬State.Chain
              H Q x y
```

### [ent_detect](ReturnEntryDetect.lean#L60)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ∀ (x y : X),
      (∃ H J,
          pmv_pair
              Q H J ∧
            State.Chain
              H Q x y) ∨
        ∀ (H J : X → X → Prop),
          pmv_pair
              Q H J →
            ¬State.Chain
                H Q x y
```

## ReturnEntryDirection

### [ent_directed](ReturnEntryDirection.lean#L38)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      ∃ t,
        ¬ent_same
            Q e t t e
```

### [ent_active](ReturnEntryDirection.lean#L46)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    (∃ t,
        ¬ent_same
            Q e t t e) →
      ¬rb_still
          Q e
```

### [ent_diagonal](ReturnEntryDirection.lean#L64)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (rg_recur
        Q M ↔
      ∃ G,
        pmv_pair
            Q G G ∧
          State.Chain
            G Q e e)
```

## ReturnEntryFaces

### [ent_eq_kernel](ReturnEntryFaces.lean#L40)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N P : X → X → Prop},
  cpx_base
      Q e o M →
    cpx_base
        P e o N →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
          (ent_kernel
            Q e)
          (ent_kernel
            P e)
```

### [ent_neg_kernel](ReturnEntryFaces.lean#L49)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
      (ent_kernel
        (po_flip
          Q o)
        e)
      (ent_kernel
        Q e)
```

### [ent_both](ReturnEntryFaces.lean#L70)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
        (ent_kernel
          (State.Links
            K)
          e)
        (ent_kernel
          Q e) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
        (ent_kernel
          (State.Links
            L)
          e)
        (ent_kernel
          Q e)
```

### [ent_faces](ReturnEntryFaces.lean#L88)

Theorem · Shared comparison and its two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ent_datum
        Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
          (ent_kernel
            (State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true))
            e)
          (ent_kernel
            Q e) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
          (ent_kernel
            (State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false))
            e)
          (ent_kernel
            Q e)
```

## ReturnEntryFailure

### [ent_failure](ReturnEntryFailure.lean#L36)

Theorem · Growing quaternion counterexample

```lean
∃ X Q e o M,
  ent_frame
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
        (¬∀ (D : X → X → Prop),
              pmv_pair
                  Q D D →
                ∀ (y u v : X),
                  D e u →
                    D y v →
                      ent_same
                        Q e y u v) ∧
          ¬ent_datum
                Q ∧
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

## ReturnEntryFrame

### [ent_frame](ReturnEntryFrame.lean#L38)

Def · Equivalent modular input, Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ent_marked](ReturnEntryFrame.lean#L50)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M ↔
    cpx_base
        Q e o M ∧
      rg_recur
        Q M
```

## ReturnEntryInput

### [datum](ReturnEntryInput.lean#L8)

Def · Standalone input, Two faces and return from the standalone input, Full recovery from the standalone input, Unconditional example

```lean
{X : Type} → (X → X → Prop) → Prop
```

## ReturnEntryKernel

### [ent_kernel](ReturnEntryKernel.lean#L37)

Def · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [ent_zero](ReturnEntryKernel.lean#L40)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o t : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e t →
      (∀ (H J : X → X → Prop),
          pmv_pair
              Q H J →
            ¬State.Chain
                H Q e t) →
        t = o
```

### [ent_total](ReturnEntryKernel.lean#L51)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ∀ (x y : X),
      ∃ t,
        ent_kernel
          Q e x y t
```

### [ent_pin](ReturnEntryKernel.lean#L62)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o u t : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e t →
      Concise.NativeIncidencePlane.Radial Q e u →
        ent_same
            Q e t e u →
          t = u
```

### [ent_unique](ReturnEntryKernel.lean#L77)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ent_kernel
        Q e x y a →
      ent_kernel
          Q e x y b →
        a = b
```

### [ent_normal](ReturnEntryKernel.lean#L83)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (∀ (x y : X),
        ∃ t,
          ent_kernel
              Q e x y t ∧
            ∀ (z : X),
              ent_kernel
                  Q e x y z →
                z = t) ∧
      (∀ (t : X),
          Concise.NativeIncidencePlane.Radial Q e t →
            ent_kernel
              Q e e t t) ∧
        (∃ k,
            Concise.NativeIncidencePlane.Radial Q e k ∧
              ∀ (x y : X),
                Q x y ↔
                  ent_kernel
                    Q e x y k) ∧
          ∀ (x y : X),
            ent_kernel
                Q e x y o ↔
              ∀ (H J : X → X → Prop),
                pmv_pair
                    Q H J →
                  ¬State.Chain
                      H Q x y
```

## ReturnEntryLevels

### [ent_level_pin](ReturnEntryLevels.lean#L38)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {M P : X → X → Prop},
  cpx_base
      Q e o M →
    P x y →
      (∀ (i j : X),
          P i j ↔
            ent_kernel
              Q e i j a) →
        ∀ (t : X),
          (∀ (i j : X),
              P i j ↔
                ent_kernel
                  Q e i j t) ↔
            t = a
```

### [ent_levels](ReturnEntryLevels.lean#L49)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e o : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidencePlane.Origin Q o →
      ∃ a,
        Concise.NativeIncidencePlane.Radial Q e a ∧
          a ≠ o ∧
            a ≠ e ∧
              po_neg
                  Q o e a ∧
                (∀ (t : X),
                    po_neg
                        Q o e t ↔
                      t = a) ∧
                  (∀ (x y : X),
                      State.Links
                          K x y ↔
                        ent_kernel
                          Q e x y a) ∧
                    (∀ (x y : X),
                        State.Links
                            L x y ↔
                          ent_kernel
                            Q e x y e) ∧
                      (∀ (t : X),
                          (∀ (x y : X),
                              State.Links
                                  K x y ↔
                                ent_kernel
                                  Q e x y t) ↔
                            t = a) ∧
                        (∀ (t : X),
                            (∀ (x y : X),
                                State.Links
                                    L x y ↔
                                  ent_kernel
                                    Q e x y t) ↔
                              t = e) ∧
                          ∀ (x y : X),
                            State.Links
                                K x y →
                              ¬State.Links
                                  L x y
```

### [ent_face_levels](ReturnEntryLevels.lean#L86)

Theorem · Shared comparison and its two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  ent_frame
      Q e o M →
    ent_datum
        Q →
      have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
      have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
      ∃ a,
        Concise.NativeIncidencePlane.Radial Q e a ∧
          a ≠ o ∧
            a ≠ e ∧
              po_neg
                  Q o e a ∧
                (∀ (t : X),
                    po_neg
                        Q o e t ↔
                      t = a) ∧
                  (∀ (x y : X),
                      State.Links
                          K x y ↔
                        ent_kernel
                          Q e x y a) ∧
                    (∀ (x y : X),
                        State.Links
                            L x y ↔
                          ent_kernel
                            Q e x y e) ∧
                      (∀ (t : X),
                          (∀ (x y : X),
                              State.Links
                                  K x y ↔
                                ent_kernel
                                  Q e x y t) ↔
                            t = a) ∧
                        (∀ (t : X),
                            (∀ (x y : X),
                                State.Links
                                    L x y ↔
                                  ent_kernel
                                    Q e x y t) ↔
                              t = e) ∧
                          ∀ (x y : X),
                            State.Links
                                K x y →
                              ¬State.Links
                                  L x y
```

## ReturnEntryOne

### [ent_one](ReturnEntryOne.lean#L37)

Theorem · From shared readings to full agreement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M H J V : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q D V →
      pmv_pair
          Q H J →
        ((∃ x y u v,
            D x u ∧
              V y v ∧
                State.Chain
                    H Q x y ∧
                  State.Chain
                    H Q u v) ↔
          ∀ (x y u v : X),
            D x u →
              V y v →
                (State.Chain
                    H Q x y ↔
                  State.Chain
                    H Q u v))
```

### [ent_relabel](ReturnEntryOne.lean#L74)

Theorem · From shared readings to full agreement

```lean
∀ {X : Type} {Q D H J V : X → X → Prop},
  sc_pair
      Q D V →
    sc_pair
        Q H J →
      have R :=
        State.Chain
          (fun x y => D y x)
          (State.Chain
            H D);
      have S :=
        State.Chain
          (fun x y => V y x)
          (State.Chain
            J V);
      sc_pair
          Q R S ∧
        ∀ (x y u v : X),
          D x u →
            V y v →
              (State.Chain
                  H Q x y ↔
                State.Chain
                  R Q u v)
```

### [ent_identity](ReturnEntryOne.lean#L88)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X},
  State.Chain
      Eq Q x y ↔
    Q x y
```

## ReturnEntryOverlap

### [ent_survives](ReturnEntryOverlap.lean#L36)

Def · Two faces and return from the standalone input, Equivalence of marked hypotheses, From shared readings to full agreement, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
```

### [ent_aligned](ReturnEntryOverlap.lean#L39)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, From shared readings to full agreement, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {a b i x u : X} {D H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    sc_pair
        Q H J →
      D x u →
        H x a → D a i → H u b → Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q i b
```

### [ent_overlap](ReturnEntryOverlap.lean#L43)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, From shared readings to full agreement, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q D H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    sc_pair
        Q H J →
      (ent_survives
          Q D H ↔
        co_overlap
          Q D H)
```

### [ent_row](ReturnEntryOverlap.lean#L65)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Existence and uniqueness of each table entry, From shared readings to full agreement, Equivalence to the previous datum, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {a x y : X} {H J : X → X → Prop},
  sc_pair
      Q H J →
    H x a →
      (State.Chain
          H Q x y ↔
        Q a y)
```

### [ent_exact](ReturnEntryOverlap.lean#L69)

Theorem · Two faces and return from the standalone input, From shared readings to full agreement, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {a b i x u : X} {D H J V : X → X → Prop},
  sc_pair
      Q D V →
    sc_pair
        Q H J →
      H x a →
        D a i →
          H u b →
            ((∀ (y v : X),
                V y v →
                  (State.Chain
                      H Q x y ↔
                    State.Chain
                      H Q u v)) ↔
              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i b)
```

## ReturnEntryPairing

### [ent_pairing](ReturnEntryPairing.lean#L39)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {M : X → X → Prop},
  uc_base
      Q e o M →
    (ent_kernel
        Q e x y t ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y x t)
```

## ReturnEntryPlus

### [ent_row_pin](ReturnEntryPlus.lean#L39)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Reconstruction of the full cubic formulas

```lean
∀ {X : Type} {Q : X → X → Prop} {e o u v : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e u → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v → v = u
```

### [ent_step](ReturnEntryPlus.lean#L47)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o u t : X} {D M N : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O t' u' : Y},
  cpx_base
      Q e o M →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
          F e E →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
              (∀ (u v : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R u v → u = v) →
                Concise.NativeIncidencePlane.Radial Q e u →
                  F t t' →
                    F u u' → (N t u ↔ Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum R E t' u')
```

### [ent_add](ReturnEntryPlus.lean#L70)

Def · Arithmetic from the comparison and one displacement

```lean
{X : Type} → (X → X → X → Prop) → X → X → (X → X → Prop) → X → X → X → Prop
```

### [ent_plus](ReturnEntryPlus.lean#L73)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b z : X} {D M N : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O a' b' z' : Y},
  cpx_base
      Q e o M →
    ent_datum
        Q →
      sc_pair
          Q D D →
        uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
            F e E →
              F o O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                  (∀ (u v : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R u v → u = v) →
                    Concise.NativeIncidencePlane.Radial Q e a →
                      Concise.NativeIncidencePlane.Radial Q e b →
                        Concise.NativeIncidencePlane.Radial Q e z →
                          F a a' →
                            F b b' →
                              F z z' →
                                (ent_add
                                    (ent_kernel
                                      Q e)
                                    e o N a b z ↔
                                  Concise.NativeIncidencePlane.Plus R E I a' b' z')
```

## ReturnEntryPolarity

### [ent_back_probe](ReturnEntryPolarity.lean#L36)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D H : X → X → Prop},
  sc_pair
      Q D D →
    (State.Chain
        H (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) x y ↔
      State.Chain
        (State.Chain
          H (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse D))
        Q x y)
```

### [ent_front_probe](ReturnEntryPolarity.lean#L46)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D H : X → X → Prop},
  sc_pair
      Q D D →
    (State.Chain
        H Q x y ↔
      State.Chain
        (State.Chain
          H D)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) x y)
```

### [ent_twist](ReturnEntryPolarity.lean#L56)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {D M N : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
        (ent_same
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) x y u v ↔
          ent_same
            Q x y u v)
```

### [ent_twist_kernel](ReturnEntryPolarity.lean#L71)

Theorem · Two faces and return from the standalone input, Projective identification and polarity, Arithmetic from the comparison and one displacement, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {D M N : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q D D →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
        (ent_kernel
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e x y t ↔
          ent_kernel
            Q e x y t)
```

## ReturnEntryPositive

### [ent_positive](ReturnEntryPositive.lean#L37)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Existence and uniqueness of each table entry, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M P T : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q P T →
      State.Chain
          P Q x y →
        State.Chain
            P Q u v →
          ∀ (H J : X → X → Prop),
            pmv_pair
                Q H J →
              State.Chain
                  H Q x y →
                State.Chain
                  H Q u v
```

### [ent_value](ReturnEntryPositive.lean#L57)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Existence and uniqueness of each table entry, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M P T : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q P T →
      State.Chain
          P Q x y →
        (ent_same
            Q x y u v ↔
          State.Chain
            P Q u v)
```

### [ent_cell](ReturnEntryPositive.lean#L63)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    Q x y →
      (ent_same
          Q x y u v ↔
        Q u v)
```

### [ent_reference](ReturnEntryPositive.lean#L69)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q H J →
      State.Chain
          H Q x y →
        ∃ t,
          ent_same
            Q x y e t
```

## ReturnEntryProduct

### [ent_mul](ReturnEntryProduct.lean#L36)

Def · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
{X : Type} → (X → X → X → Prop) → X → X → X → X → Prop
```

### [ent_invariant](ReturnEntryProduct.lean#L39)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e x y u v t : X} {H J : X → X → Prop},
  ent_datum
      Q →
    pmv_pair
        Q H J →
      H x u →
        J y v →
          (ent_kernel
              Q e x y t ↔
            ent_kernel
              Q e u v t)
```

### [ent_radial](ReturnEntryProduct.lean#L46)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q H J →
      H x a → Concise.NativeIncidencePlane.Radial Q e x → Concise.NativeIncidencePlane.Radial Q e a
```

### [ent_times_unique](ReturnEntryProduct.lean#L51)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ent_mul
        (ent_kernel
          Q e)
        e x y u →
      ent_mul
          (ent_kernel
            Q e)
          e x y v →
        u = v
```

### [ent_action](ReturnEntryProduct.lean#L61)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a j x y : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    ent_datum
        Q →
      sc_pair
          Q H J →
        H e a →
          J j e →
            H x y →
              Concise.NativeIncidencePlane.Radial Q e x →
                ent_kernel
                    Q e a e j ∧
                  ent_mul
                    (ent_kernel
                      Q e)
                    e a x y
```

### [ent_zero_mul](ReturnEntryProduct.lean#L72)

Theorem · Arithmetic from the comparison and one displacement, Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ∀ (y : X),
      ent_mul
        (ent_kernel
          Q e)
        e o y o
```

### [ent_product](ReturnEntryProduct.lean#L80)

Theorem · Product on the original axis

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ent_datum
        Q →
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Radial Q e x →
          ∃ y,
            Concise.NativeIncidencePlane.Radial Q e y ∧
              ent_mul
                  (ent_kernel
                    Q e)
                  e a x y ∧
                ∀ (z : X),
                  ent_mul
                      (ent_kernel
                        Q e)
                      e a x z →
                    z = y
```

## ReturnEntryPush

### [ent_pull_probe](ReturnEntryPush.lean#L39)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {x' y' : Y}
  {A B : Y → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F x x' →
      F y y' →
        sc_pair
            R A B →
          (State.Chain
              (ir_push
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Reverse F) A)
              Q x y ↔
            State.Chain
              A R x' y')
```

### [ent_push_same](ReturnEntryPush.lean#L49)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {x' y' u' v' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F x x' →
      F y y' →
        F u u' →
          F v v' →
            (∀ (A B : Y → Y → Prop),
                pmv_pair
                    R A B →
                  sc_pair
                    R A B) →
              ent_same
                  Q x y u v →
                ent_same
                  R x' y' u' v'
```

### [ent_push_into](ReturnEntryPush.lean#L60)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e x y t : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E O x' y' t' : Y} {N' : Y → Y → Prop},
  cpx_base
      R E O N' →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
      F e E →
        F x x' →
          F y y' →
            F t t' →
              ent_kernel
                  Q e x y t →
                ent_kernel
                  R E x' y' t'
```

### [ent_push_kernel](ReturnEntryPush.lean#L70)

Theorem · Two faces and return from the standalone input, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Return and exact meaning of membership

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y t : X} {M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E O x' y' t' : Y} {N' : Y → Y → Prop},
  cpx_base
      Q e o M →
    cpx_base
        R E O N' →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
        F e E →
          F x x' →
            F y y' →
              F t t' →
                (ent_kernel
                    Q e x y t ↔
                  ent_kernel
                    R E x' y' t')
```

### [ent_push_aligned](ReturnEntryPush.lean#L77)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e x y t : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E x' y' t' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F x x' →
        F y y' →
          F t t' →
            (∀ (A B : Y → Y → Prop),
                pmv_pair
                    R A B →
                  sc_pair
                    R A B) →
              ent_kernel
                  Q e x y t →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned R E t' ∧
                  ent_same
                    R x' y' E t'
```

### [ent_push_representative](ReturnEntryPush.lean#L86)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e x y t : X} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
  {E x' y' t' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F →
    F e E →
      F x x' →
        F y y' →
          F t t' →
            (∀ (A B : Y → Y → Prop),
                pmv_pair
                    R A B →
                  sc_pair
                    R A B) →
              (∀ (a b : Y), R a b → R b a) →
                ent_kernel
                    Q e x y t →
                  ∃ w,
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow R w t' ∧
                      ent_kernel
                        R E x' y' w
```

## ReturnEntrySelection

### [entry_equal](ReturnEntrySelection.lean#L26)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Pt F},
  ent_same
      Concise.TransverseLab.Q x y u v ↔
    Concise.TransverseLab.h x y = Concise.TransverseLab.h u v
```

### [entry_kernel](ReturnEntrySelection.lean#L30)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y t : Concise.TransverseLab.Pt F},
  ent_kernel
      Concise.TransverseLab.Q Concise.TransverseLab.pe x y t ↔
    Concise.NativeIncidencePlane.Radial Concise.TransverseLab.Q Concise.TransverseLab.pe t ∧
      t.fst = Concise.TransverseLab.Skew.conj (Concise.TransverseLab.h x y)
```

### [entry_commutative](ReturnEntrySelection.lean#L40)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ent_datum
      Concise.TransverseLab.Q ↔
    ∀ (a b : F), a * b = b * a
```

### [entry_one_implies](ReturnEntrySelection.lean#L46)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y : Concise.TransverseLab.Pt F},
  ¬ent_same
        Concise.TransverseLab.Q x y y x →
    (∀ (A B : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
        pmv_pair
            Concise.TransverseLab.Q A B →
          ∀ (u v : Concise.TransverseLab.Pt F),
            A x u →
              B y v →
                ent_same
                  Concise.TransverseLab.Q x y u v) →
      ent_datum
        Concise.TransverseLab.Q
```

### [entry_single](ReturnEntrySelection.lean#L57)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F],
  ent_datum
      Concise.TransverseLab.Q ↔
    ∃ x y,
      ¬ent_same
            Concise.TransverseLab.Q x y y x ∧
        ∀ (A B : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
          pmv_pair
              Concise.TransverseLab.Q A B →
            ∀ (u v : Concise.TransverseLab.Pt F),
              A x u →
                B y v →
                  ent_same
                    Concise.TransverseLab.Q x y u v
```

## ReturnEntrySparse

### [ent_orders](ReturnEntrySparse.lean#L37)

Theorem · Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {R A B C D : X → X → Prop} {x y z : X},
  cpx_datum
      R →
    sc_pair
        R A B →
      sc_pair
          R C D →
        State.Chain
            A C x y →
          State.Chain
              C A x z →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow R y z
```

### [ent_sparse](ReturnEntrySparse.lean#L52)

Theorem · Two faces and return from the standalone input, From shared readings to full agreement, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      (pmx_datum
          Q ↔
        ∀ (D H : X → X → Prop),
          pmv_pair
              Q D D →
            pmv_pair
                Q H H →
              ent_survives
                Q D H)
```

### [ent_every](ReturnEntrySparse.lean#L72)

Theorem · Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {D H J V : X → X → Prop},
  pmx_datum
      Q →
    pmv_pair
        Q D V →
      pmv_pair
          Q H J →
        D x u →
          V y v →
            (State.Chain
                H Q x y ↔
              State.Chain
                H Q u v)
```

## ReturnEntrySummary

### [ent_literal](ReturnEntrySummary.lean#L35)

Theorem · Two faces and return from the standalone input, Full recovery from the standalone input, Unconditional example

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ReturnInput.datum Q ↔
    ent_datum
      Q
```

### [ent_summary](ReturnEntrySummary.lean#L38)

Theorem · Two faces and return from the standalone input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ReturnInput.datum Q →
    ∃ e o a,
      e ≠ o ∧
        a ≠ e ∧
          po_neg
              Q o e a ∧
            have B :=
              ent_kernel
                Q e;
            have P := fun x y => B x y a;
            have T := fun x y => B x y e;
            have K := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true;
            have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
            (∀ (x y : X), ∃ t, B x y t ∧ ∀ (z : X), B x y z → z = t) ∧
              (∀ (x y t : X),
                  B y x t ↔ Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing P e x y t) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                    (State.Links
                      K)
                    P ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                      (State.Links
                        L)
                      T ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                        (ent_kernel
                          (State.Links
                            K)
                          e)
                        B ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                          (ent_kernel
                            (State.Links
                              L)
                            e)
                          B ∧
                        (∀ (U V : X → X → X → Prop),
                            rf_solution
                                Q e U V ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree U
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P e true) ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree V
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P e false)) ∧
                          rf_solution
                              Q e K L ∧
                            rf_solution
                                (State.Links
                                  K)
                                e K L ∧
                              rf_solution
                                  (State.Links
                                    L)
                                  e K L ∧
                                Concise.ReturnInput.datum
                                    (State.Links
                                      K) ∧
                                  Concise.ReturnInput.datum
                                      (State.Links
                                        L) ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ L)
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ
                                          K) ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS L)
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS K)
```

### [ent_full](ReturnEntrySummary.lean#L67)

Theorem · Full recovery from the standalone input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ReturnInput.datum Q →
    (∀ (P : X → X → Prop),
        pmx_map
            Q P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P) ∧
      ∃ e o M D N,
        have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
        ent_frame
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
                              ent_frame
                                  (State.Links
                                    K)
                                  e o N ∧
                                ent_frame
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
                                                  Concise.ReturnInput.datum
                                                      (State.Links
                                                        K) ∧
                                                    Concise.ReturnInput.datum
                                                        (State.Links
                                                          L) ∧
                                                      (∀ (n m : Nat),
                                                          fold_record
                                                            K n
                                                            (fold_record
                                                              L m
                                                              (Concise.ReturnInput.datum Q ∧
                                                                ent_frame
                                                                    Q e o M ∧
                                                                  ent_frame
                                                                      (State.Links
                                                                        K)
                                                                      e o N ∧
                                                                    ent_frame
                                                                        (State.Links
                                                                          L)
                                                                        e o
                                                                        (State.Chain
                                                                          (po_neg
                                                                            P o)
                                                                          N) ∧
                                                                      rf_solution
                                                                        Q e K L))) ∧
                                                        ∃ Y R G E F, ⋯
```

### [ent_exists](ReturnEntrySummary.lean#L116)

Theorem · Unconditional example

```lean
∃ X Q, Concise.ReturnInput.datum Q
```

## ReturnEntryTimes

### [ent_inj](ReturnEntryTimes.lean#L39)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b : X} {D M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {a' : Y},
  cpx_base
      Q e o M →
    sc_pair
        Q D D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
        Concise.NativeIncidencePlane.Radial Q e a →
          Concise.NativeIncidencePlane.Radial Q e b → F a a' → F b a' → a = b
```

### [ent_forward](ReturnEntryTimes.lean#L48)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x : X} {D M : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O x' : Y},
  cpx_base
      Q e o M →
    sc_pair
        Q D D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
        F e E →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
            Concise.NativeIncidencePlane.Radial Q e x → F x x' → Concise.NativeIncidencePlane.Radial R E x'
```

### [ent_times](ReturnEntryTimes.lean#L56)

Theorem · Arithmetic from the comparison and one displacement

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a x y : X} {D M N : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O a' x' y' : Y},
  cpx_base
      Q e o M →
    ent_datum
        Q →
      sc_pair
          Q D D →
        uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
            F e E →
              F o O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                  (∀ (u v : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R u v → u = v) →
                    Concise.NativeIncidencePlane.Radial Q e a →
                      Concise.NativeIncidencePlane.Radial Q e x →
                        Concise.NativeIncidencePlane.Radial Q e y →
                          F a a' →
                            F x x' →
                              F y y' →
                                (ent_mul
                                    (ent_kernel
                                      Q e)
                                    e a x y ↔
                                  Concise.NativeIncidencePlane.Times R E I a' x' y')
```

## ReturnEntryTower

### [ent_tower](ReturnEntryTower.lean#L38)

Theorem · Full recovery from the standalone input

```lean
∀ {X : Type} {Q : X → X → Prop},
  ent_datum
      Q →
    (∀ (P : X → X → Prop),
        pmx_map
            Q P →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q P) ∧
      ∃ e o M D N,
        have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
        ent_frame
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
                              ent_frame
                                  (State.Links
                                    K)
                                  e o N ∧
                                ent_frame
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
                                                  ent_datum
                                                      (State.Links
                                                        K) ∧
                                                    ent_datum
                                                        (State.Links
                                                          L) ∧
                                                      (∀ (n m : Nat),
                                                          fold_record
                                                            K n
                                                            (fold_record
                                                              L m
                                                              (ent_datum
                                                                  Q ∧
                                                                ent_frame
                                                                    Q e o M ∧
                                                                  ent_frame
                                                                      (State.Links
                                                                        K)
                                                                      e o N ∧
                                                                    ent_frame
                                                                        (State.Links
                                                                          L)
                                                                        e o
                                                                        (State.Chain
                                                                          (po_neg
                                                                            P o)
                                                                          N) ∧
                                                                      rf_solution
                                                                        Q e K L))) ∧
                                                        ∃ Y R G E F, ⋯
```

### [ent_membership](ReturnEntryTower.lean#L95)

Theorem · Return and exact meaning of membership

```lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  ((∀ (e : X) (K L : X → X → X → Prop),
        rf_solution
            Q e K L →
          fold_record
            K n
            (fold_record
              L m P)) ↔
      ent_datum
          Q →
        P) ∧
    ((∃ e K L,
        rf_solution
            Q e K L ∧
          fold_record
            K n
            (fold_record
              L m P)) ↔
      ent_datum
          Q ∧
        P)
```

### [ent_inhabited](ReturnEntryTower.lean#L105)

Theorem · Unconditional example

```lean
∃ X Q e o K L,
  ent_datum
      Q ∧
    rf_solution
        Q e K L ∧
      Concise.NativeIncidencePlane.Origin Q o ∧
        (∀ (x : X),
            (∃ A B,
                rf_solution
                  Q x A B) ↔
              State.DistinctAxis
                  Q x ∧
                L x x o) ∧
          ∀ (P : Prop) (n m : Nat),
            fold_record
                K n
                (fold_record
                  L m P) ↔
              P
```

## ReturnEntryValue

### [ent_same](ReturnEntryValue.lean#L37)

Def · Equivalent modular input, Two faces and return from the standalone input, Equivalence of marked hypotheses, Existence and uniqueness of each table entry, Equivalence to the previous datum, Projective identification and polarity, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [ent_equiv](ReturnEntryValue.lean#L40)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop},
  (∀ (x y : X),
      ent_same
        Q x y x y) ∧
    (∀ (x y u v : X),
        ent_same
            Q x y u v →
          ent_same
            Q u v x y) ∧
      ∀ (x y u v i j : X),
        ent_same
            Q x y u v →
          ent_same
              Q u v i j →
            ent_same
              Q x y i j
```

### [ent_forget](ReturnEntryValue.lean#L47)

Theorem · Two faces and return from the standalone input, Existence and uniqueness of each table entry, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X},
  ent_same
      Q x y u v →
    (Q x y ↔ Q u v)
```

### [ent_move](ReturnEntryValue.lean#L52)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y u v : X} {M P T : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q P T →
      P x a →
        P u b →
          ent_same
              Q x y u v →
            ent_same
              Q a y b v
```

### [ent_flip](ReturnEntryValue.lean#L66)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ent_same
        Q x y u v →
      ent_same
        Q y x v u
```

### [ent_coarsest](ReturnEntryValue.lean#L82)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {W : X → X → X → X → Prop},
  (∀ (x y u v : X), W x y u v → (Q x y ↔ Q u v)) →
    (∀ (H J : X → X → Prop),
        pmv_pair
            Q H J →
          ∀ (x y u v i j : X), W x y u v → H x i → H u j → W i y j v) →
      W x y u v →
        ent_same
          Q x y u v
```

### [ent_column](ReturnEntryValue.lean#L96)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b x y u v : X} {M P T : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q P T →
      P y a →
        P v b →
          ent_same
              Q x y u v →
            ent_same
              Q x a u b
```

### [ent_complete](ReturnEntryValue.lean#L100)

Theorem · Two faces and return from the standalone input, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {P T : X → X → Prop},
  pmx_datum
      Q →
    pmv_pair
        Q P T →
      P x u →
        T y v →
          ent_same
            Q x y u v
```

## ReturnMotionBinary

### [pmr_binary](ReturnMotionBinary.lean#L36)

Def · Distinguishing motions and the exceptional case

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [pmr_same](ReturnMotionBinary.lean#L40)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {k x y : X},
  (∀ (x y : X), Q x y → Q y x) →
    pmr_binary
        Q k →
      (Concise.NativeIncidencePlane.Same Q k x y ↔ (Q x k ↔ Q y k))
```

### [pmr_bridge](ReturnMotionBinary.lean#L48)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e k : X} {D : X → X → Prop},
  pmr_binary
      Q e →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      D k e →
        pmr_binary
          Q k
```

### [pmr_parallel](ReturnMotionBinary.lean#L61)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    (∀ (z : X),
        pmr_binary
          Q z) →
      pmx_map
          Q M →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M
```

### [pmr_carry](ReturnMotionBinary.lean#L82)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {a b k x y : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmr_binary
        Q k →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        M a b → (Q a k ↔ Q b k) → M x y → (Q x k ↔ Q y k)
```

## ReturnMotionBlank

### [pmr_auto](ReturnMotionBlank.lean#L37)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    rb_still
        Q e →
      rg_recur
        Q M
```

### [pmr_blank](ReturnMotionBlank.lean#L48)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (pmx_base
        Q e o M ∧
      ¬¬∃ z, Concise.NativeIncidencePlane.Origin Q z) ↔
    cpx_base
      Q e o M
```

### [pmr_depart](ReturnMotionBlank.lean#L60)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    ¬M e o →
      cpx_base
          Q e o M ∧
        ¬Q e e
```

## ReturnMotionCompact

### [pmr_exception](ReturnMotionCompact.lean#L37)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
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

### [pmr_compact](ReturnMotionCompact.lean#L50)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    ¬Q e e →
      cpx_base
          Q e o M ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

### [pmr_distinguish](ReturnMotionCompact.lean#L61)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    rg_recur
        Q M →
      ¬Q e e →
        ∃ P J i j t,
          pmv_pair
              Q P J ∧
            P e i ∧ J j e ∧ Q i t ∧ ¬Q j t
```

## ReturnMotionFlip

### [pmr_independent](ReturnMotionFlip.lean#L37)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o z : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        (∀ (z : X),
            pmr_binary
              Q z) →
          (∀ (z : X), ∃ T, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧ T z e) →
            (∀ (x y : X),
                sx_quiet
                    Q e x →
                  sx_quiet
                      Q f x →
                    sx_quiet
                        Q e y →
                      sx_quiet
                          Q f y →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
              sx_quiet
                  Q e z →
                sx_quiet
                    Q f z →
                  ¬¬∃ V,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q V ∧
                          ∀ (a b : X), V a b → (Q a e ↔ Q b e) ∧ (Q a f → ¬Q b f)
```

### [pmr_binary_project](ReturnMotionFlip.lean#L76)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {M V : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        (∀ (z : X),
            pmr_binary
              Q z) →
          (∀ (x y : X),
              sx_quiet
                  Q e x →
                sx_quiet
                    Q f x →
                  sx_quiet
                      Q e y →
                    sx_quiet
                        Q f y →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q V →
              (∀ (a b : X), V a b → (Q a e ↔ Q b e) ∧ (Q a f → ¬Q b f)) →
                Q x e →
                  Q y e →
                    Concise.NativeIncidencePlane.Same Q f x y →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

## ReturnMotionLab

### [pmr_read](ReturnMotionLab.lean#L37)

Theorem · Two faces and return from the standalone input, Equivalence of marked hypotheses, Equivalence to the previous datum, Arithmetic from the comparison and one displacement, Product on the original axis, Distinguishing motions and the exceptional case, Shared comparison and its two levels, Reconstruction of the full cubic formulas, Full recovery from the standalone input, Return and exact meaning of membership, Unconditional example, Tests in the skew plane models, Growing quaternion counterexample

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    ¬rb_still
          Q e →
      cpx_base
          Q e o M ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

### [pmr_move](ReturnMotionLab.lean#L81)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    (∃ a, a ≠ o ∧ ¬∃ z, Q e z ∧ Q a z) →
      ¬rb_still
          Q e
```

### [pmr_miss](ReturnMotionLab.lean#L92)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      ∃ a, a ≠ o ∧ ¬∃ z, Q e z ∧ Q a z
```

### [pmr_marked](ReturnMotionLab.lean#L107)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (pmx_base
        Q e o M ∧
      rg_recur
          Q M ∧
        ∃ a, a ≠ o ∧ ¬∃ z, Q e z ∧ Q a z) ↔
    cpx_base
        Q e o M ∧
      rg_recur
        Q M
```

## ReturnMotionOmission

### [pmr_partial](ReturnMotionOmission.lean#L37)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    ¬∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a →
          ∃ P R,
            sc_pair
                Q P R ∧
              P e a
```

## ReturnMotionStop

### [pmr_stage](ReturnMotionStop.lean#L35)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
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
                Concise.NativeIncidencePlane.Origin Q o →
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
                    (∀ (x y : X),
                        sx_quiet
                            Q e x →
                          sx_quiet
                              Q f x →
                            sx_quiet
                                Q e y →
                              sx_quiet
                                  Q f y →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y) →
                      pmx_stage
                        Q e o
```

### [pmr_empty](ReturnMotionStop.lean#L78)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
      Q e o M →
    Concise.NativeIncidencePlane.Origin Q o →
      cpx_base
          Q e o M ∧
        ∀ (A : X → X → Prop),
          pmx_map
              Q A →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q A
```

### [pmr_still](ReturnMotionStop.lean#L122)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  pmx_base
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

## ReturnMotionThree

### [pmr_collapse](ReturnMotionThree.lean#L37)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {a b c i j x y : X} (r : X → X → Prop),
  (∀ {x y : X}, r x y → r y x) →
    (∀ {x y z : X}, r x y → r y z → r x z) →
      (∀ (i : X), r i a ∨ r i b ∨ r i c) → ¬r x y → ¬r i x → ¬r i y → ¬r j x → ¬r j y → r i j
```

### [pmr_three](ReturnMotionThree.lean#L60)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {a b c x y u v : X} {M : X → X → Prop} (r : X → X → Prop),
  (∀ {x y : X}, r x y → r y x) →
    (∀ {x y z : X}, r x y → r y z → r x z) →
      (∀ (i : X), r i a ∨ r i b ∨ r i c) →
        ¬r a b →
          ¬r a c →
            ¬r b c →
              (∀ (t : X), ∃ z, M z t) →
                (∀ {x y z w : X}, M x y → M z w → r x z → r y w) → M x u → M y v → ¬r x y → r u v → False
```

## ReturnMotionTurnback

### [pmr_turnback](ReturnMotionTurnback.lean#L35)

Theorem · Distinguishing motions and the exceptional case

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o y t : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_step
        Q e o M →
      sx_quiet
          Q e f →
        Q e e →
          (∀ (z : X), Concise.NativeIncidencePlane.Radial Q e z → z = e ∨ z = o) →
            (¬∃ z, Q e z ∧ Q o z) →
              Q o t →
                (∀ (k : X),
                    Q e k →
                      ∃ D a,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                          D k a ∧ (a = e ∨ a = o)) →
                  M e y → y = o
```

## ReturnPhaseClosure

### [zph_norms](ReturnPhaseClosure.lean#L37)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ {a b c : X},
        State.SquareValue
            Q e f a →
          State.SquareValue
              Q e f b →
            Concise.NativeIncidencePlane.Times Q e f a b c →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f c c) →
      State.NormsCentral
        Q e f
```

### [zph_lift](ReturnPhaseClosure.lean#L49)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.NormsCentral
        Q e f →
      Concise.NativeIncidencePlane.Times Q e f x x a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
          Concise.NativeIncidencePlane.Times Q e f a b e →
            ∃ y,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y ∧
                Concise.NativeIncidencePlane.Times Q e f x y e
```

### [zph_swap](ReturnPhaseClosure.lean#L66)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        Concise.NativeIncidencePlane.Times Q e f x y e →
          Concise.NativeIncidencePlane.Times Q e f x i z →
            Concise.NativeIncidencePlane.Times Q e f j x z →
              ∃ w,
                Concise.NativeIncidencePlane.Times Q e f x j w ∧
                  Concise.NativeIncidencePlane.Times Q e f i x w
```

## ReturnPhaseNorms

### [zph_return](ReturnPhaseNorms.lean#L38)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a → ∃ r, Concise.NativeIncidencePlane.Times Q e f r r a) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
        i ≠ j →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f ↔
            ∀ {x y a b c z : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
                Concise.NativeIncidencePlane.Times Q e f x y e →
                  State.SquareValue
                      Q e f a →
                    Concise.NativeIncidencePlane.Plus Q e f i a b →
                      Concise.NativeIncidencePlane.Plus Q e f j a c →
                        Concise.NativeIncidencePlane.Times Q e f x b z →
                          Concise.NativeIncidencePlane.Times Q e f b x z ∨
                            Concise.NativeIncidencePlane.Times Q e f c x z)
```

### [zph_before](ReturnPhaseNorms.lean#L67)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i j t : X} {M J P : X → X → Prop},
  pmx_base
      Q e o M →
    rg_recur
        Q M →
      pmv_pair
          Q P J →
        P e i →
          J j e →
            Q i t →
              ¬Q j t →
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
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          R E I r s ∧
                                        r ≠ s ∧
                                          ((∀ (A B : X → X → Prop),
                                                pmv_pair
                                                    Q A B →
                                                  have T := fun x y => ∃ z, B z x ∧ P z y;
                                                  Exists ⋯) ↔
                                              pmx_datum
                                                Q) ∧
                                            (pmx_datum
                                                Q ↔
                                              ∀ {x y a b c z : Y},
                                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                    R E I x y →
                                                  Concise.NativeIncidencePlane.Times R E I x y E →
                                                    State.SquareValue
                                                        R E I a →
                                                      ⋯)
```

## ReturnPhaseShift

### [zph_shift](ReturnPhaseShift.lean#L37)

Theorem · Arithmetic from the comparison and one displacement, Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e b →
      (Concise.NativeIncidencePlane.Plus Q e f a b z ↔
        a = o ∧ b = z ∨
          ∃ t u,
            Concise.NativeIncidencePlane.Times Q e f a t b ∧
              Concise.NativeIncidencePlane.Plus Q e f e t u ∧ Concise.NativeIncidencePlane.Times Q e f a u z)
```

### [zph_step](ReturnPhaseShift.lean#L58)

Theorem · Arithmetic from the comparison and one displacement, Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e t →
      Concise.NativeIncidencePlane.Radial Q e u →
        (Concise.NativeIncidencePlane.Plus Q e f e t u ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e t u)
```

### [zph_intrinsic_shift](ReturnPhaseShift.lean#L65)

Theorem · Arithmetic from the comparison and one displacement, Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e b →
      (Concise.NativeIncidencePlane.Plus Q e f a b z ↔
        a = o ∧ b = z ∨
          ∃ t u,
            Concise.NativeIncidencePlane.Times Q e f a t b ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e t u ∧
                Concise.NativeIncidencePlane.Times Q e f a u z)
```

## ReturnPhaseTraces

### [zph_stay](ReturnPhaseTraces.lean#L36)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        Concise.NativeIncidencePlane.Times Q e f x y e →
          Concise.NativeIncidencePlane.Times Q e f x i z →
            Concise.NativeIncidencePlane.Times Q e f i x z →
              State.CommutesAt
                Q e f x j
```

### [zph_trace](ReturnPhaseTraces.lean#L53)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j x y t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        Concise.NativeIncidencePlane.Times Q e f x y e →
          (∀ {z : X},
              Concise.NativeIncidencePlane.Times Q e f x i z →
                Concise.NativeIncidencePlane.Times Q e f i x z ∨
                  Concise.NativeIncidencePlane.Times Q e f j x z) →
            Concise.NativeIncidencePlane.Plus Q e f i j t →
              State.CommutesAt
                Q e f x t
```

### [zph_difference](ReturnPhaseTraces.lean#L70)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        Concise.NativeIncidencePlane.Times Q e f x y e →
          (∀ {a b c z : X},
              State.SquareValue
                  Q e f a →
                Concise.NativeIncidencePlane.Plus Q e f i a b →
                  Concise.NativeIncidencePlane.Plus Q e f j a c →
                    Concise.NativeIncidencePlane.Times Q e f x b z →
                      Concise.NativeIncidencePlane.Times Q e f b x z ∨
                        Concise.NativeIncidencePlane.Times Q e f c x z) →
            State.SquareValue
                Q e f a →
              State.CommutesAt
                Q e f x a
```

### [zph_fixed](ReturnPhaseTraces.lean#L94)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e x →
      (∀ {a : X},
          State.SquareValue
              Q e f a →
            State.CommutesAt
              Q e f x a) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
          State.CommutesAt
            Q e f x a
```

## ReturnPhaseUnoriented

### [zph_units](ReturnPhaseUnoriented.lean#L37)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.NormsCentral
        Q e f →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a → ∃ r, Concise.NativeIncidencePlane.Times Q e f r r a) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
          (∀ {x y z : X},
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
                Concise.NativeIncidencePlane.Times Q e f x y e →
                  Concise.NativeIncidencePlane.Times Q e f x i z →
                    Concise.NativeIncidencePlane.Times Q e f i x z ∨
                      Concise.NativeIncidencePlane.Times Q e f j x z) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              Concise.NativeIncidencePlane.Times Q e f a b e →
                State.CommutesAt
                  Q e f i a
```

### [zph_centre](ReturnPhaseUnoriented.lean#L57)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.NormsCentral
        Q e f →
      Concise.NativeIncidencePlane.Radial Q e i →
        (∀ {a b : X},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              Concise.NativeIncidencePlane.Times Q e f a b e →
                State.CommutesAt
                  Q e f i a) →
          State.ScalarCentre
            Q e f i
```

### [zph_iff](ReturnPhaseUnoriented.lean#L77)

Theorem · Algebraic criterion and translation

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (a : X),
        Concise.NativeIncidencePlane.Radial Q e a → ∃ r, Concise.NativeIncidencePlane.Times Q e f r r a) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
        i ≠ j →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f ↔
            (∀ {a b c : X},
                State.SquareValue
                    Q e f a →
                  State.SquareValue
                      Q e f b →
                    Concise.NativeIncidencePlane.Times Q e f a b c →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f c c) ∧
              ∀ {x y z : X},
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
                  Concise.NativeIncidencePlane.Times Q e f x y e →
                    Concise.NativeIncidencePlane.Times Q e f x i z →
                      Concise.NativeIncidencePlane.Times Q e f i x z ∨
                        Concise.NativeIncidencePlane.Times Q e f j x z)
```

## ReturnTransverseLabCentral

### [normal_cross](ReturnTransverseLabCentral.lean#L14)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (x y : F),
  x * Concise.TransverseLab.Skew.conj y + y * Concise.TransverseLab.Skew.conj x =
    Concise.TransverseLab.Skew.conj y * x + Concise.TransverseLab.Skew.conj x * y
```

### [normal_cancel](ReturnTransverseLabCentral.lean#L24)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {i : F},
  i ≠ Concise.TransverseLab.Skew.conj i →
    ∀ {a b c d : F},
      a + b = c + d →
        a * Concise.TransverseLab.Skew.conj i + b * i = c * Concise.TransverseLab.Skew.conj i + d * i → a = c
```

### [central_nonreal](ReturnTransverseLabCentral.lean#L36)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {i : F},
  (∀ (a : F), a * i = i * a) → i ≠ Concise.TransverseLab.Skew.conj i → ∀ (x y : F), x * y = y * x
```

## ReturnTransverseLabEntries

### [entry_inclusion](ReturnTransverseLabEntries.lean#L24)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Pt F},
  (∀ (P J : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
      pmv_pair
          Concise.TransverseLab.Q P J →
        (∃ z, P x z ∧ Concise.TransverseLab.Q z y) → ∃ w, P u w ∧ Concise.TransverseLab.Q w v) ↔
    Concise.TransverseLab.h x y = Concise.TransverseLab.Skew.zero ∨
      Concise.TransverseLab.h x y = Concise.TransverseLab.h u v
```

### [entry_agreement](ReturnTransverseLabEntries.lean#L56)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y u v : Concise.TransverseLab.Pt F},
  (∀ (P J : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
      pmv_pair
          Concise.TransverseLab.Q P J →
        ((∃ z, P x z ∧ Concise.TransverseLab.Q z y) ↔ ∃ w, P u w ∧ Concise.TransverseLab.Q w v)) ↔
    Concise.TransverseLab.h x y = Concise.TransverseLab.h u v
```

### [entry_at_reference](ReturnTransverseLabEntries.lean#L73)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F),
  Concise.TransverseLab.h Concise.TransverseLab.pe
      (Concise.TransverseLab.Skew.conj a, Concise.TransverseLab.Skew.zero) =
    a
```

### [entry_conjugate](ReturnTransverseLabEntries.lean#L76)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] (a : F) (x y : Concise.TransverseLab.Pt F),
  Concise.TransverseLab.h (Concise.TransverseLab.sm a x)
      (Concise.TransverseLab.sm (Concise.TransverseLab.Skew.conj (Concise.TransverseLab.Skew.inv a)) y) =
    a * Concise.TransverseLab.h x y * Concise.TransverseLab.Skew.inv a
```

### [entry_transport](ReturnTransverseLabEntries.lean#L82)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F]
  {A B : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop},
  pmv_pair
      Concise.TransverseLab.Q A B →
    ∃ a,
      a ≠ Concise.TransverseLab.Skew.zero ∧
        ∀ (x y u v : Concise.TransverseLab.Pt F),
          A x u →
            B y v →
              Concise.TransverseLab.h u v = a * Concise.TransverseLab.h x y * Concise.TransverseLab.Skew.inv a
```

### [entry_central](ReturnTransverseLabEntries.lean#L102)

Theorem · Tests in the skew plane models

```lean
∀ {F : Type} [inst : Concise.TransverseLab.Skew F] {x y : Concise.TransverseLab.Pt F},
  (∀ (A B : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
      pmv_pair
          Concise.TransverseLab.Q A B →
        ∀ (u v : Concise.TransverseLab.Pt F),
          A x u →
            B y v →
              ∀ (P J : Concise.TransverseLab.Pt F → Concise.TransverseLab.Pt F → Prop),
                pmv_pair
                    Concise.TransverseLab.Q P J →
                  (∃ z, P x z ∧ Concise.TransverseLab.Q z y) → ∃ w, P u w ∧ Concise.TransverseLab.Q w v) ↔
    ∀ (a : F), a * Concise.TransverseLab.h x y = Concise.TransverseLab.h x y * a
```

