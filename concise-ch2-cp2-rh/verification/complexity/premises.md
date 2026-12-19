# Complexity proof inventory

The replay covers 32 local theorems and 0 other local declarations. Local names omit `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.`. Ancestor namespaces use their last component.

Each path follows direct references in types and proof terms from the nearest root. A path establishes reachability. To see which premises remain, read the complete root statements, including implications inside the conclusions. Lean checks the arguments supplied at each application during replay.

Binder numbers follow the outer quantifiers and arrows in order. Bold names mark proposition premises. The audit lists references present only in the proof separately from statement references, which may also occur in the proof.

## Datum entry `complexity_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. **`given`** (`And`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Concise.ContactInput.observe`, `Profile.Bridge`, `branch_alternatives`, `branch_axis`, `branch_common`, `branch_examples`, `branch_faces`, `branch_identify`, `branch_level`, `branch_match`, `branch_through`, `branch_unit`, `polar_select`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.ah_coordinates`, `Joint.au_criterion`, `Joint.au_fixed`, `Joint.au_solution`, `Joint.hs_common_unit`, `Joint.hs_dual`, `Joint.hs_face_order`, `Joint.hs_member_rule`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rax_solution_iff`, `Joint.rgc_eval`, `Joint.rgc_partner`, `Joint.rw_grid`, `Joint.rw_marked`, `Joint.rw_step`, `Joint.sx_quiet`, `Contact.Agree`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `ActiveLink`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.ap_value`, `Joint.hs_member`, `Joint.hs_unit`, `Joint.rax_solution`, `State.Links`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`

```lean
∀ {X : Type} {Q : X → X → Prop},
  ((∃ x y, Q x y) ∧
      (∀ (x k t : X),
          Q k t ↔
            ∃ o d z,
              Concise.NativeIncidencePlane.Origin Q o ∧
                ActiveLink
                    Q x k d o ∧
                  ActiveLink
                      Q d o x z ∧
                    Q t z) ∧
        ∀ (e x : X),
          Q e e →
            Contact.A Q e x →
              ∃ T,
                (SameViews
                      Q T ∨
                    ∀ (i j : X), ¬T i j) ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      ∀ (a : X),
                        Contact.A Q e a →
                          (S x a ↔
                            ReadThrough
                              Q T
                              (ReadThrough
                                Q S T)
                              e a)) →
    (∃ e, Q e e) ∧
      ∀ (e : X),
        Q e e →
          ∃ o f K L,
            Concise.NativeIncidencePlane.Origin Q o ∧
              Joint.rax_solution
                  Q e K L ∧
                have result :=
                  (∀ (i : X),
                      (Joint.hs_unit
                            K i ↔
                          LocalBook.SameRow Q e i) ∧
                        (Joint.hs_unit
                            L i ↔
                          LocalBook.SameRow Q e i)) ∧
                    (¬State.Links
                            K e e ∧
                        State.Links
                          L e e) ∧
                      ((∀ (x y : X),
                            Q x y ↔
                              State.Links
                                L x y) ∧
                          (∀ (t u : X),
                              Profile.IntrinsicSum Q t u o ↔
                                ∀ (x : X),
                                  State.Links
                                      L x t ↔
                                    State.Links
                                      K x u) ∧
                            (∀ (t u : X),
                                Profile.IntrinsicSum Q t u o ↔
                                  ∀ (x : X),
                                    State.Links
                                        K t x ↔
                                      Q u x) ∧
                              ∀ (x y : X),
                                ReadThrough
                                    Q
                                    (State.Links
                                      K)
                                    (State.Links
                                      K)
                                    x y ↔
                                  Q x y) ∧
                        (∀ (T : X → X → Prop),
                            have face :=
                              (∀ (i j : X),
                                  T i j ↔
                                    State.Links
                                      K i j) ∨
                                ∀ (i j : X),
                                  T i j ↔
                                    State.Links
                                      L i j;
                            (((SameViews
                                      Q T ∨
                                    ∀ (i j : X), ¬T i j) ∧
                                  ∀ (S : X → X → Prop),
                                    SameViews
                                        Q S →
                                      ∀ (t : X),
                                        Contact.A Q e t →
                                          (S e t ↔
                                            ReadThrough
                                              Q T
                                              (ReadThrough
                                                Q S T)
                                              e t)) ↔
                                face) ∧
                              (face →
                                SameViews
                                    Q T ∧
                                  ∀ (S : X → X → Prop),
                                    SameViews
                                        Q S →
                                      ∀ (i j : X),
                                        ReadThrough
                                            Q T
                                            (ReadThrough
                                              Q S T)
                                            i j ↔
                                          S i j)) ∧
                          (∀ (x : X),
                              ∃ a b,
                                Joint.ap_value
                                    Q e o x e a ∧
                                  Joint.ap_value
                                      Q e o x f b ∧
                                    ∀ (y : X),
                                      LocalBook.SameRow Q x y ↔
                                        Joint.ap_value
                                            Q e o y e a ∧
                                          Joint.ap_value
                                            Q e o y f b) ∧
                            (∀ (b : X),
                                OrbitPlane.Aligned Q e b →
                                  ∃ t,
                                    Q e t ∧
                                      Joint.ap_value
                                          Q e o t f b ∧
                                        ∀ (u : X),
                                          LocalBook.SameRow Q t u ↔
                                            Q e u ∧
                                              Joint.ap_value
                                                Q e o u f b) ∧
                              (∀ (x y : X),
                                  have shared := fun p =>
                                    (∃ b,
                                        Joint.ap_value
                                            Q e o x p b ∧
                                          Joint.ap_value
                                            Q e o y p b) ∧
                                      ∀ (t b : X),
                                        Joint.ap_value
                                            Q e o x t b →
                                          Joint.ap_value
                                              Q e o y t b →
                                            Joint.ap_value
                                              Q e o p t b;
                                  ∃ p a,
                                    shared p ∧
                                      (∀ (r : X),
                                          shared r ↔ LocalBook.SameRow Q p r) ∧
                                        Joint.ap_value
                                            Q e o p p a ∧
                                          ((Concise.NativeIncidencePlane.Origin Q p ∧
                                              (¬∃ t,
                                                    State.Links
                                                        L x t ∧
                                                      State.Links
                                                        L y t) ∧
                                                ¬∃ u,
                                                    State.Links
                                                        K x u ∧
                                                      State.Links
                                                        K y u) ∨
                                            ¬LocalBook.SameRow Q a o ∧
                                              ∃ t u,
                                                Joint.am_mul
                                                    Q e o a t p ∧
                                                  Profile.IntrinsicSum
                                                      Q t u o ∧
                                                    (∀ (v : X),
                                                        Joint.am_mul
                                                            Q e o a v p →
                                                          LocalBook.SameRow Q t
                                                            v) ∧
                                                      State.Links
                                                          L x t ∧
                                                        State.Links
                                                            L y t ∧
                                                          State.Links
                                                              K x u ∧
                                                            State.Links
                                                                K y u ∧
                                                              (LocalBook.SameRow
                                                                  Q x y ∨
                                                                ¬Contact.A Q x y ∧
                                                                  ∀ (A : X → Prop),
                                                                    ((∃ v,
                                                                          State.Links
                                                                              L x v ∧
                                                                            State.Links
                                                                                L y v ∧
                                                                              ∀ (z : X),
                                                                                A z →
                                                                                  State.Links
                                                                                    L z v) ↔
                                                                        ∀ (z : X),
                                                                          A z →
                                                                            State.Links
                                                                              L z t) ∧
                                                                      ((∃ v,
                                                                          State.Links
                                                                              K x v ∧
                                                                            State.Links
                                                                                K y v ∧
                                                                              ∀ (z : X),
                                                                                A z →
                                                                                  State.Links
                                                                                    K z v) ↔
                                                                        ∀ (z : X),
                                                                          A z →
                                                                            State.Links
                                                                              K z u)))) ∧
                                (∀ (R : X → X → Prop),
                                    SameViews
                                        Q R →
                                      (∃ t, R e t) ∧
                                        ∀ (x t : X),
                                          R x t →
                                            (∀ (S : X → X → Prop),
                                                SameViews
                                                    Q S →
                                                  (S x t ↔ ∀ (u v : X), R u v ↔ S u v)) ∧
                                              ∃ a b,
                                                Joint.ap_value
                                                    Q e o x t b ∧
                                                  Joint.am_mul
                                                      Q e o a b e ∧
                                                    ¬LocalBook.SameRow Q b o ∧
                                                      (∀ (u v : X),
                                                          R u v ↔
                                                            Joint.ap_value
                                                              Q e o u v b) ∧
                                                        (∀ (u v : X),
                                                            (∀ (i : X), R u i ↔ Q v i) ↔
                                                              Joint.am_mul
                                                                Q e o a u v) ∧
                                                          (∀ (c : X),
                                                              Joint.am_mul
                                                                  Q e o c b e →
                                                                LocalBook.SameRow
                                                                  Q a c) ∧
                                                            ∀ (u : X),
                                                              ∃ v,
                                                                Joint.am_mul
                                                                    Q e o a u v ∧
                                                                  ∀ (S : X → X → Prop),
                                                                    SameViews
                                                                        Q S →
                                                                      ∀ (i : X),
                                                                        ReadThrough
                                                                            Q R S u i ↔
                                                                          S v i) ∧
                                  (∀ (x : X),
                                      Contact.A Q e x →
                                        have returns := fun T =>
                                          (SameViews
                                                Q T ∨
                                              ∀ (i j : X), ¬T i j) ∧
                                            ∀ (S : X → X → Prop),
                                              SameViews
                                                  Q S →
                                                ∀ (t : X),
                                                  Contact.A Q e t →
                                                    (S x t ↔
                                                      ReadThrough
                                                        Q T
                                                        (ReadThrough
                                                          Q S T)
                                                        e t);
                                        (∃ T, returns T) ∧
                                          (∀ (i : X),
                                              ∃ j,
                                                Joint.am_mul
                                                    Q e o x i j ∧
                                                  ∀ (T : X → X → Prop),
                                                    returns T →
                                                      ∀ (S : X → X → Prop),
                                                        SameViews
                                                            Q S →
                                                          ∀ (t : X),
                                                            ReadThrough
                                                                Q T
                                                                (ReadThrough
                                                                  Q S T)
                                                                i t ↔
                                                              S j t) ∧
                                            ((Concise.NativeIncidencePlane.Origin Q x ∧
                                                ∀ (T : X → X → Prop), returns T ↔ ∀ (i j : X), ¬T i j) ∨
                                              ¬Concise.NativeIncidencePlane.Origin Q x ∧
                                                ∃ T U a b,
                                                  returns T ∧
                                                    returns U ∧
                                                      (∀ (t : X), T e t ↔ Q a t) ∧
                                                        (∀ (t : X), U e t ↔ Q b t) ∧
                                                          Profile.IntrinsicSum
                                                              Q a b o ∧
                                                            (¬∀ (i j : X), T i j ↔ U i j) ∧
                                                              ∀ (V : X → X → Prop),
                                                                returns V →
                                                                  (∀ (i j : X), T i j ↔ V i j) ∨
                                                                    ∀ (i j : X), U i j ↔ V i j)) ∧
                                    (∀ (R : X → X → Prop),
                                        SameViews
                                            Q R →
                                          ∀ (x : X),
                                            ((∀ (i : X), ¬R x i) ∧
                                                ∀ (y : X),
                                                  (∀ (i : X), R x i ↔ Q y i) ↔
                                                    Concise.NativeIncidencePlane.Origin Q y) ∨
                                              (∃ s, R x s) ∧
                                                (∀ (s : X),
                                                    R x s →
                                                      (∃ t,
                                                          R x t ∧
                                                            ¬LocalBook.SameRow
                                                                Q s t) ∧
                                                        ∃ z, Q z s ∧ ¬∀ (i : X), R x i ↔ Q z i) ∧
                                                  ∀ (s t : X),
                                                    R x s →
                                                      R x t →
                                                        ¬LocalBook.SameRow Q s
                                                              t →
                                                          (∀ (z : X),
                                                              (∀ (i : X), R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
                                                            (∀ (S : X → X → Prop),
                                                                SameViews
                                                                    Q S →
                                                                  ∀ (i : X),
                                                                    ReadThrough
                                                                        Q R S x i ↔
                                                                      ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
                                                              ∃ p a v,
                                                                (∃ b,
                                                                    Joint.ap_value
                                                                        Q e o s p b ∧
                                                                      Joint.ap_value
                                                                        Q e o t p b) ∧
                                                                  (∀ (i b : X),
                                                                      Joint.ap_value
                                                                          Q e o s i b →
                                                                        Joint.ap_value
                                                                            Q e o t i b →
                                                                          Joint.ap_value
                                                                            Q e o p i b) ∧
                                                                    Joint.ap_value
                                                                        Q e o p p a ∧
                                                                      ¬LocalBook.SameRow
                                                                            Q a o ∧
                                                                        Joint.am_mul
                                                                            Q e o a v p ∧
                                                                          (∀ (i : X), R x i ↔ Q v i) ∧
                                                                            ∀ (S : X → X → Prop),
                                                                              SameViews
                                                                                  Q S →
                                                                                ∀ (i : X),
                                                                                  ReadThrough
                                                                                      Q R S x i ↔
                                                                                    S v i) ∧
                                      (∀ (R : X → X → Prop),
                                          SameViews
                                              Q R →
                                            (∀ (S : X → X → Prop),
                                                SameViews
                                                    Q S →
                                                  SameViews
                                                    Q
                                                    (ReadThrough
                                                      Q R S)) ∧
                                              ∃ T,
                                                SameViews
                                                    Q T ∧
                                                  (∀ (x y : X),
                                                      (∀ (a : X), R x a ↔ Q y a) ↔ ∀ (a : X), T y a ↔ Q x a) ∧
                                                    (∀ (x : X),
                                                        ∃ y,
                                                          (∀ (a : X), R x a ↔ Q y a) ∧
                                                            (∀ (z : X),
                                                                (∀ (a : X), R x a ↔ Q z a) ↔
                                                                  LocalBook.SameRow
                                                                    Q y z) ∧
                                                              ∀ (z : X),
                                                                (∀ (a : X), R x a ↔ Q z a) →
                                                                  ∀ (S : X → X → Prop),
                                                                    SameViews
                                                                        Q S →
                                                                      ∀ (t : X),
                                                                        ReadThrough
                                                                            Q R S x t ↔
                                                                          S z t) ∧
                                                      ∀ (y : X),
                                                        ∃ x,
                                                          (∀ (a : X), T y a ↔ Q x a) ∧
                                                            (∀ (z : X),
                                                                (∀ (a : X), T y a ↔ Q z a) ↔
                                                                  LocalBook.SameRow
                                                                    Q x z) ∧
                                                              ∀ (z : X),
                                                                (∀ (a : X), T y a ↔ Q z a) →
                                                                  ∀ (S : X → X → Prop),
                                                                    SameViews
                                                                        Q S →
                                                                      ∀ (t : X),
                                                                        ReadThrough
                                                                            Q T S y t ↔
                                                                          S z t) ∧
                                        (∃ n,
                                            Profile.IntrinsicSum Q e
                                                n o ∧
                                              (∃ i, Q n i) ∧ ¬∃ t, Q e t ∧ Q n t) ∧
                                          (∃ x,
                                              Q e x ∧
                                                ¬LocalBook.SameRow Q e x ∧
                                                  ∃ t,
                                                    Q e t ∧
                                                      Q x t ∧
                                                        ∀ (u : X),
                                                          Q e u →
                                                            Q x u →
                                                              LocalBook.SameRow
                                                                Q t u) ∧
                                            ∃ t u,
                                              Q e t ∧
                                                Q e u ∧
                                                  ¬LocalBook.SameRow Q t u;
                result ∧
                  Joint.hs_member
                    K L result
```

## Closed model `complexity_model`

- **Outer binders**  none
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `ActiveLink`, `complexity_return`, `polar_closed`, `polar_recover`, `Joint.hs_member`, `Contact.Agree`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.ap_value`, `Joint.hs_unit`, `Joint.rax_solution`, `State.Links`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`

```lean
∃ X Q e o f K L,
  Q e e ∧
    Concise.NativeIncidencePlane.Origin Q o ∧
      Joint.rax_solution
          Q e K L ∧
        (∀ (i : X),
            (Joint.hs_unit
                  K i ↔
                LocalBook.SameRow Q e i) ∧
              (Joint.hs_unit
                  L i ↔
                LocalBook.SameRow Q e i)) ∧
          (¬State.Links
                  K e e ∧
              State.Links
                L e e) ∧
            ((∀ (x y : X),
                  Q x y ↔
                    State.Links
                      L x y) ∧
                (∀ (t u : X),
                    Profile.IntrinsicSum Q t u o ↔
                      ∀ (x : X),
                        State.Links
                            L x t ↔
                          State.Links
                            K x u) ∧
                  (∀ (t u : X),
                      Profile.IntrinsicSum Q t u o ↔
                        ∀ (x : X),
                          State.Links
                              K t x ↔
                            Q u x) ∧
                    ∀ (x y : X),
                      ReadThrough
                          Q
                          (State.Links
                            K)
                          (State.Links
                            K)
                          x y ↔
                        Q x y) ∧
              (∀ (T : X → X → Prop),
                  have face :=
                    (∀ (i j : X),
                        T i j ↔
                          State.Links
                            K i j) ∨
                      ∀ (i j : X),
                        T i j ↔
                          State.Links
                            L i j;
                  (((SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (t : X),
                              Contact.A Q e t →
                                (S e t ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e t)) ↔
                      face) ∧
                    (face →
                      SameViews
                          Q T ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i j : X),
                              ReadThrough
                                  Q T
                                  (ReadThrough
                                    Q S T)
                                  i j ↔
                                S i j)) ∧
                (∀ (x : X),
                    ∃ a b,
                      Joint.ap_value
                          Q e o x e a ∧
                        Joint.ap_value
                            Q e o x f b ∧
                          ∀ (y : X),
                            LocalBook.SameRow Q x y ↔
                              Joint.ap_value
                                  Q e o y e a ∧
                                Joint.ap_value
                                  Q e o y f b) ∧
                  (∀ (b : X),
                      OrbitPlane.Aligned Q e b →
                        ∃ t,
                          Q e t ∧
                            Joint.ap_value
                                Q e o t f b ∧
                              ∀ (u : X),
                                LocalBook.SameRow Q t u ↔
                                  Q e u ∧
                                    Joint.ap_value
                                      Q e o u f b) ∧
                    (∀ (x y : X),
                        have shared := fun p =>
                          (∃ b,
                              Joint.ap_value
                                  Q e o x p b ∧
                                Joint.ap_value
                                  Q e o y p b) ∧
                            ∀ (t b : X),
                              Joint.ap_value
                                  Q e o x t b →
                                Joint.ap_value
                                    Q e o y t b →
                                  Joint.ap_value
                                    Q e o p t b;
                        ∃ p a,
                          shared p ∧
                            (∀ (r : X), shared r ↔ LocalBook.SameRow Q p r) ∧
                              Joint.ap_value
                                  Q e o p p a ∧
                                ((Concise.NativeIncidencePlane.Origin Q p ∧
                                    (¬∃ t,
                                          State.Links
                                              L x t ∧
                                            State.Links
                                              L y t) ∧
                                      ¬∃ u,
                                          State.Links
                                              K x u ∧
                                            State.Links
                                              K y u) ∨
                                  ¬LocalBook.SameRow Q a o ∧
                                    ∃ t u,
                                      Joint.am_mul
                                          Q e o a t p ∧
                                        Profile.IntrinsicSum Q t u
                                            o ∧
                                          (∀ (v : X),
                                              Joint.am_mul
                                                  Q e o a v p →
                                                LocalBook.SameRow Q t v) ∧
                                            State.Links
                                                L x t ∧
                                              State.Links
                                                  L y t ∧
                                                State.Links
                                                    K x u ∧
                                                  State.Links
                                                      K y u ∧
                                                    (LocalBook.SameRow Q x y ∨
                                                      ¬Contact.A Q x y ∧
                                                        ∀ (A : X → Prop),
                                                          ((∃ v,
                                                                State.Links
                                                                    L x v ∧
                                                                  State.Links
                                                                      L y v ∧
                                                                    ∀ (z : X),
                                                                      A z →
                                                                        State.Links
                                                                          L z v) ↔
                                                              ∀ (z : X),
                                                                A z →
                                                                  State.Links
                                                                    L z t) ∧
                                                            ((∃ v,
                                                                State.Links
                                                                    K x v ∧
                                                                  State.Links
                                                                      K y v ∧
                                                                    ∀ (z : X),
                                                                      A z →
                                                                        State.Links
                                                                          K z v) ↔
                                                              ∀ (z : X),
                                                                A z →
                                                                  State.Links
                                                                    K z u)))) ∧
                      (∀ (R : X → X → Prop),
                          SameViews
                              Q R →
                            (∃ t, R e t) ∧
                              ∀ (x t : X),
                                R x t →
                                  (∀ (S : X → X → Prop),
                                      SameViews
                                          Q S →
                                        (S x t ↔ ∀ (u v : X), R u v ↔ S u v)) ∧
                                    ∃ a b,
                                      Joint.ap_value
                                          Q e o x t b ∧
                                        Joint.am_mul
                                            Q e o a b e ∧
                                          ¬LocalBook.SameRow Q b o ∧
                                            (∀ (u v : X),
                                                R u v ↔
                                                  Joint.ap_value
                                                    Q e o u v b) ∧
                                              (∀ (u v : X),
                                                  (∀ (i : X), R u i ↔ Q v i) ↔
                                                    Joint.am_mul
                                                      Q e o a u v) ∧
                                                (∀ (c : X),
                                                    Joint.am_mul
                                                        Q e o c b e →
                                                      LocalBook.SameRow Q a
                                                        c) ∧
                                                  ∀ (u : X),
                                                    ∃ v,
                                                      Joint.am_mul
                                                          Q e o a u v ∧
                                                        ∀ (S : X → X → Prop),
                                                          SameViews
                                                              Q S →
                                                            ∀ (i : X),
                                                              ReadThrough
                                                                  Q R S u i ↔
                                                                S v i) ∧
                        (∀ (x : X),
                            Contact.A Q e x →
                              have returns := fun T =>
                                (SameViews
                                      Q T ∨
                                    ∀ (i j : X), ¬T i j) ∧
                                  ∀ (S : X → X → Prop),
                                    SameViews
                                        Q S →
                                      ∀ (t : X),
                                        Contact.A Q e t →
                                          (S x t ↔
                                            ReadThrough
                                              Q T
                                              (ReadThrough
                                                Q S T)
                                              e t);
                              (∃ T, returns T) ∧
                                (∀ (i : X),
                                    ∃ j,
                                      Joint.am_mul
                                          Q e o x i j ∧
                                        ∀ (T : X → X → Prop),
                                          returns T →
                                            ∀ (S : X → X → Prop),
                                              SameViews
                                                  Q S →
                                                ∀ (t : X),
                                                  ReadThrough
                                                      Q T
                                                      (ReadThrough
                                                        Q S T)
                                                      i t ↔
                                                    S j t) ∧
                                  ((Concise.NativeIncidencePlane.Origin Q x ∧
                                      ∀ (T : X → X → Prop), returns T ↔ ∀ (i j : X), ¬T i j) ∨
                                    ¬Concise.NativeIncidencePlane.Origin Q x ∧
                                      ∃ T U a b,
                                        returns T ∧
                                          returns U ∧
                                            (∀ (t : X), T e t ↔ Q a t) ∧
                                              (∀ (t : X), U e t ↔ Q b t) ∧
                                                Profile.IntrinsicSum
                                                    Q a b o ∧
                                                  (¬∀ (i j : X), T i j ↔ U i j) ∧
                                                    ∀ (V : X → X → Prop),
                                                      returns V →
                                                        (∀ (i j : X), T i j ↔ V i j) ∨
                                                          ∀ (i j : X), U i j ↔ V i j)) ∧
                          (∀ (R : X → X → Prop),
                              SameViews
                                  Q R →
                                ∀ (x : X),
                                  ((∀ (i : X), ¬R x i) ∧
                                      ∀ (y : X),
                                        (∀ (i : X), R x i ↔ Q y i) ↔
                                          Concise.NativeIncidencePlane.Origin Q y) ∨
                                    (∃ s, R x s) ∧
                                      (∀ (s : X),
                                          R x s →
                                            (∃ t,
                                                R x t ∧
                                                  ¬LocalBook.SameRow Q s t) ∧
                                              ∃ z, Q z s ∧ ¬∀ (i : X), R x i ↔ Q z i) ∧
                                        ∀ (s t : X),
                                          R x s →
                                            R x t →
                                              ¬LocalBook.SameRow Q s t →
                                                (∀ (z : X), (∀ (i : X), R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
                                                  (∀ (S : X → X → Prop),
                                                      SameViews
                                                          Q S →
                                                        ∀ (i : X),
                                                          ReadThrough
                                                              Q R S x i ↔
                                                            ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
                                                    ∃ p a v,
                                                      (∃ b,
                                                          Joint.ap_value
                                                              Q e o s p b ∧
                                                            Joint.ap_value
                                                              Q e o t p b) ∧
                                                        (∀ (i b : X),
                                                            Joint.ap_value
                                                                Q e o s i b →
                                                              Joint.ap_value
                                                                  Q e o t i b →
                                                                Joint.ap_value
                                                                  Q e o p i b) ∧
                                                          Joint.ap_value
                                                              Q e o p p a ∧
                                                            ¬LocalBook.SameRow
                                                                  Q a o ∧
                                                              Joint.am_mul
                                                                  Q e o a v p ∧
                                                                (∀ (i : X), R x i ↔ Q v i) ∧
                                                                  ∀ (S : X → X → Prop),
                                                                    SameViews
                                                                        Q S →
                                                                      ∀ (i : X),
                                                                        ReadThrough
                                                                            Q R S x i ↔
                                                                          S v i) ∧
                            (∀ (R : X → X → Prop),
                                SameViews
                                    Q R →
                                  (∀ (S : X → X → Prop),
                                      SameViews
                                          Q S →
                                        SameViews
                                          Q
                                          (ReadThrough
                                            Q R S)) ∧
                                    ∃ T,
                                      SameViews
                                          Q T ∧
                                        (∀ (x y : X), (∀ (a : X), R x a ↔ Q y a) ↔ ∀ (a : X), T y a ↔ Q x a) ∧
                                          (∀ (x : X),
                                              ∃ y,
                                                (∀ (a : X), R x a ↔ Q y a) ∧
                                                  (∀ (z : X),
                                                      (∀ (a : X), R x a ↔ Q z a) ↔
                                                        LocalBook.SameRow Q y
                                                          z) ∧
                                                    ∀ (z : X),
                                                      (∀ (a : X), R x a ↔ Q z a) →
                                                        ∀ (S : X → X → Prop),
                                                          SameViews
                                                              Q S →
                                                            ∀ (t : X),
                                                              ReadThrough
                                                                  Q R S x t ↔
                                                                S z t) ∧
                                            ∀ (y : X),
                                              ∃ x,
                                                (∀ (a : X), T y a ↔ Q x a) ∧
                                                  (∀ (z : X),
                                                      (∀ (a : X), T y a ↔ Q z a) ↔
                                                        LocalBook.SameRow Q x
                                                          z) ∧
                                                    ∀ (z : X),
                                                      (∀ (a : X), T y a ↔ Q z a) →
                                                        ∀ (S : X → X → Prop),
                                                          SameViews
                                                              Q S →
                                                            ∀ (t : X),
                                                              ReadThrough
                                                                  Q T S y t ↔
                                                                S z t) ∧
                              (∃ n,
                                  Profile.IntrinsicSum Q e n o ∧
                                    (∃ i, Q n i) ∧ ¬∃ t, Q e t ∧ Q n t) ∧
                                (∃ x,
                                    Q e x ∧
                                      ¬LocalBook.SameRow Q e x ∧
                                        ∃ t,
                                          Q e t ∧
                                            Q x t ∧
                                              ∀ (u : X),
                                                Q e u →
                                                  Q x u →
                                                    LocalBook.SameRow Q t u) ∧
                                  ∃ t u,
                                    Q e t ∧ Q e u ∧ ¬LocalBook.SameRow Q t u
```

## Local helpers

### `branch_entry`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `x`, 12. `y`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `And.left`, `OrbitPlane.Aligned`, `frame_direction`, `Joint.am_mul`, `Joint.am_refl`, `Joint.ap_compat`, `Joint.ap_contact`, `Joint.ap_total`, `LocalBook.SameRow`, `Contact.A`, `Contact.Row`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or.resolve_right`
- **Statement dependencies**  `Joint.ap_value`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_axis` → `branch_entry`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ∀ (x y : X),
        Q x y ↔
          Joint.ap_value
            Q e o x y e
```

### `branch_cases`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `x`, 12. `y`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `branch_entry`, `Joint.am_refl`, `Joint.ap_compat`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.ap_value`, `Joint.hs_row_cases`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `Joint.rw_marked`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_match` → `branch_unique` → `branch_cases`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e → ∀ (x y : X), Q x y ∨ ¬Q x y
```

### `branch_unique`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `t`, 10. `u`, 11. `x`, 12. `y`, 13. **`w`** (`Joint.rw_marked`), 14. **`ee`** (`other`), 15. **`apart`** (`Not`), 16. **`xt`** (`other`), 17. **`yt`** (`other`), 18. **`xu`** (`other`), 19. **`yu`** (`other`)
- **Proof dependencies beyond the statement**  `branch_cases`, `Joint.hs_row_cases`, `Joint.rd_common`, `False.elim`, `Iff.intro`, `Or`, `Or.casesOn`, `Or.resolve_right`
- **Statement dependencies**  `Joint.rw_marked`, `LocalBook.SameRow`, `Not`
- **Shortest path**  `complexity_return` → `branch_match` → `branch_unique`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f t u x y : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ¬LocalBook.SameRow Q x y →
        Q x t → Q y t → Q x u → Q y u → LocalBook.SameRow Q t u
```

### `branch_single`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `x`, 12. `y`, 13. **`a`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_unique`, `self_dichotomy`, `Joint.am_rev`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Joint.rw_marked`, `LocalBook.SameRow`, `Contact.A`, `Exists`, `Not`
- **Shortest path**  `complexity_return` → `branch_examples` → `branch_single`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ∀ (x y : X),
        ¬Contact.A Q x y →
          ∃ t,
            Q x t ∧ Q y t ∧ ∀ (u : X), Q x u → Q y u → LocalBook.SameRow Q t u
```

### `branch_difference`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `b`, 10. `d`, 11. `t`, 12. `x`, 13. `y`, 14. **`w`** (`Joint.rw_marked`), 15. **`dy`** (`Profile.IntrinsicSum`), 16. **`yt`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.right`, `Joint.ag_laws`, `Joint.ag_laws.cancel`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.an_group`, `Joint.ap_add`, `Joint.ap_compat`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.ra_origin`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.intro`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.ap_value`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_common` → `branch_pin` → `branch_difference`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f b d t x y : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q y d x →
      Joint.ap_value
          Q e o y t b →
        (Joint.ap_value
            Q e o x t b ↔
          Joint.ap_value
            Q e o d t o)
```

### `branch_pin`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. `x`, 11. `y`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.IntrinsicSum`, `branch_difference`, `Joint.ad_axis`, `Joint.ag_laws`, `Joint.ag_laws.inverse`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_star_zero`, `Joint.am_zero_right`, `Joint.an_group`, `Joint.ap_add`, `Joint.ap_compat`, `Joint.ap_linear`, `Joint.ap_swap`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.az_rotate`, `Joint.hs_ray_split`, `Joint.ra_origin`, `Profile.ProbeSum`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Joint.ap_value`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_common` → `branch_pin`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X),
      ∃ p,
        (∃ b,
            Joint.ap_value
                Q e o x p b ∧
              Joint.ap_value
                Q e o y p b) ∧
          ∀ (t b : X),
            Joint.ap_value
                Q e o x t b →
              Joint.ap_value
                  Q e o y t b →
                Joint.ap_value
                  Q e o p t b
```

### `branch_pin_unique`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. `y`, 11. `p`, 12. `r`, 13. **`w`** (`Joint.rw_marked`), 14. **`atP`** (`Exists`), 15. **`atR`** (`Exists`), 16. **`first`** (`forall`), 17. **`second`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `Joint.hs_probe_identify`, `Exists.casesOn`
- **Statement dependencies**  `And`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`
- **Shortest path**  `complexity_return` → `branch_common` → `branch_pin_unique`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x y p r : X},
  Joint.rw_marked
      Q e o f M D P →
    (∃ b,
        Joint.ap_value
            Q e o x p b ∧
          Joint.ap_value
            Q e o y p b) →
      (∃ b,
          Joint.ap_value
              Q e o x r b ∧
            Joint.ap_value
              Q e o y r b) →
        (∀ (t b : X),
            Joint.ap_value
                Q e o x t b →
              Joint.ap_value
                  Q e o y t b →
                Joint.ap_value
                  Q e o p t b) →
          (∀ (t b : X),
              Joint.ap_value
                  Q e o x t b →
                Joint.ap_value
                    Q e o y t b →
                  Joint.ap_value
                    Q e o r t b) →
            LocalBook.SameRow Q p r
```

### `branch_normal`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. `y`, 11. `p`, 12. **`w`** (`Joint.rw_marked`), 13. **`ee`** (`other`), 14. **`atP`** (`Exists`), 15. **`pin`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_entry`, `Joint.ad_axis`, `Joint.ah_anisotropic`, `Joint.ah_symmetric`, `Joint.am_cancel`, `Joint.am_compose`, `Joint.am_congr`, `Joint.am_is_zero`, `Joint.am_move`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_star`, `Joint.am_total`, `Joint.am_unit`, `Joint.ap_divide`, `Joint.ap_linear`, `Joint.ap_swap`, `Joint.aq_comm`, `Joint.pmx_map`, `Joint.ro_cases`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_common` → `branch_normal`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x y p : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∃ b,
          Joint.ap_value
              Q e o x p b ∧
            Joint.ap_value
              Q e o y p b) →
        (∀ (t b : X),
            Joint.ap_value
                Q e o x t b →
              Joint.ap_value
                  Q e o y t b →
                Joint.ap_value
                  Q e o p t b) →
          ∃ a,
            Joint.ap_value
                Q e o p p a ∧
              ((Concise.NativeIncidencePlane.Origin Q p ∧ ¬∃ t, Q x t ∧ Q y t) ∨
                ¬LocalBook.SameRow Q a o ∧
                  ∃ t,
                    Joint.am_mul
                        Q e o a t p ∧
                      Q x t ∧
                        Q y t ∧
                          ∀ (u : X),
                            Joint.am_mul
                                Q e o a u p →
                              LocalBook.SameRow Q t u)
```

### `branch_faces`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`sol`** (`Joint.rax_solution`), 14. **`k`** (`forall`), 15. **`l`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `Joint.ag_laws`, `Joint.ag_laws.cancel`, `Joint.ag_laws.inverse`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.an_group`, `Joint.an_swap`, `Joint.au_pair`, `Joint.hs_face_order`, `Joint.hs_flip_symm`, `Joint.pmx_map`, `Joint.po_flip`, `Joint.po_neg`, `Joint.rw_column`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Profile.Seed.Equivalent`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.rax_solution`, `Joint.rw_marked`, `State.Links`, `Iff`
- **Shortest path**  `complexity_return` → `branch_faces`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Joint.rax_solution
          Q e K L →
        (∀ (x y z : X),
            K x y z ↔
              Joint.ac_compact
                Q e o x y z) →
          (∀ (x y z : X),
              L x y z ↔
                Joint.ac_partner
                  Q e o x y z) →
            (∀ (x y : X),
                Q x y ↔
                  State.Links
                    L x y) ∧
              (∀ (t u : X),
                  Profile.IntrinsicSum Q t u o ↔
                    ∀ (x : X),
                      State.Links
                          L x t ↔
                        State.Links
                          K x u) ∧
                (∀ (t u : X),
                    Profile.IntrinsicSum Q t u o ↔
                      ∀ (x : X),
                        State.Links
                            K t x ↔
                          Q u x) ∧
                  ∀ (x y : X),
                    ReadThrough
                        Q
                        (State.Links
                          K)
                        (State.Links
                          K)
                        x y ↔
                      Q x y
```

### `branch_extend`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `t`, 12. `u`, 13. `x`, 14. `y`, 15. **`w`** (`Joint.rw_marked`), 16. **`ee`** (`other`), 17. **`back`** (`forall`), 18. **`col`** (`forall`), 19. **`xt`** (`other`), 20. **`yt`** (`other`), 21. **`tu`** (`Profile.IntrinsicSum`), 22. **`apart`** (`Not`), 23. `A`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `branch_unique`, `Joint.ag_laws.inverse`, `Joint.an_group`, `Joint.pmx_map`, `Joint.rw_column`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_common` → `branch_extend`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f t u x y : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x y : X),
          Q x y ↔
            State.Links
              L x y) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    L x t ↔
                  State.Links
                    K x u) →
          Q x t →
            Q y t →
              Profile.IntrinsicSum Q t u o →
                ¬LocalBook.SameRow Q x y →
                  ∀ (A : X → Prop),
                    ((∃ v,
                          State.Links
                              L x v ∧
                            State.Links
                                L y v ∧
                              ∀ (z : X),
                                A z →
                                  State.Links
                                    L z v) ↔
                        ∀ (z : X),
                          A z →
                            State.Links
                              L z t) ∧
                      ((∃ v,
                          State.Links
                              K x v ∧
                            State.Links
                                K y v ∧
                              ∀ (z : X),
                                A z →
                                  State.Links
                                    K z v) ↔
                        ∀ (z : X),
                          A z →
                            State.Links
                              K z u)
```

### `branch_common`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`col`** (`forall`), 15. `x`, 16. `y`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_extend`, `branch_normal`, `branch_pin`, `branch_pin_unique`, `Joint.ag_laws.inverse`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.ap_compat`, `Joint.hs_row_cases`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.elim`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_common`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x y : X),
          Q x y ↔
            State.Links
              L x y) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    L x t ↔
                  State.Links
                    K x u) →
          ∀ (x y : X),
            have shared := fun p =>
              (∃ b,
                  Joint.ap_value
                      Q e o x p b ∧
                    Joint.ap_value
                      Q e o y p b) ∧
                ∀ (t b : X),
                  Joint.ap_value
                      Q e o x t b →
                    Joint.ap_value
                        Q e o y t b →
                      Joint.ap_value
                        Q e o p t b;
            ∃ p a,
              shared p ∧
                (∀ (r : X), shared r ↔ LocalBook.SameRow Q p r) ∧
                  Joint.ap_value
                      Q e o p p a ∧
                    ((Concise.NativeIncidencePlane.Origin Q p ∧
                        (¬∃ t,
                              State.Links
                                  L x t ∧
                                State.Links
                                  L y t) ∧
                          ¬∃ u,
                              State.Links
                                  K x u ∧
                                State.Links
                                  K y u) ∨
                      ¬LocalBook.SameRow Q a o ∧
                        ∃ t u,
                          Joint.am_mul
                              Q e o a t p ∧
                            Profile.IntrinsicSum Q t u o ∧
                              (∀ (v : X),
                                  Joint.am_mul
                                      Q e o a v p →
                                    LocalBook.SameRow Q t v) ∧
                                State.Links
                                    L x t ∧
                                  State.Links
                                      L y t ∧
                                    State.Links
                                        K x u ∧
                                      State.Links
                                          K y u ∧
                                        (LocalBook.SameRow Q x y ∨
                                          ¬Contact.A Q x y ∧
                                            ∀ (A : X → Prop),
                                              ((∃ v,
                                                    State.Links
                                                        L x v ∧
                                                      State.Links
                                                          L y v ∧
                                                        ∀ (z : X),
                                                          A z →
                                                            State.Links
                                                              L z v) ↔
                                                  ∀ (z : X),
                                                    A z →
                                                      State.Links
                                                        L z t) ∧
                                                ((∃ v,
                                                    State.Links
                                                        K x v ∧
                                                      State.Links
                                                          K y v ∧
                                                        ∀ (z : X),
                                                          A z →
                                                            State.Links
                                                              K z v) ↔
                                                  ∀ (z : X),
                                                    A z →
                                                      State.Links
                                                        K z u)))
```

### `branch_coordinates`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`xa`** (`Joint.ap_value`), 14. **`xb`** (`Joint.ap_value`), 15. `y`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Joint.ah_coordinates`, `Joint.am_refl`, `Joint.ap_compat`, `Joint.ap_unique`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mpr`
- **Statement dependencies**  `And`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`
- **Shortest path**  `complexity_return` → `branch_axis` → `branch_coordinates`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ap_value
        Q e o x e a →
      Joint.ap_value
          Q e o x f b →
        ∀ (y : X),
          LocalBook.SameRow Q x y ↔
            Joint.ap_value
                Q e o y e a ∧
              Joint.ap_value
                Q e o y f b
```

### `branch_axis`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `b`, 12. **`axis`** (`OrbitPlane.Aligned`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `Profile.IntrinsicSum`, `branch_coordinates`, `branch_entry`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.ap_coordinates`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `OrbitPlane.Aligned`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_axis`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ∀ (b : X),
        OrbitPlane.Aligned Q e b →
          ∃ t,
            Q e t ∧
              Joint.ap_value
                  Q e o t f b ∧
                ∀ (u : X),
                  LocalBook.SameRow Q t u ↔
                    Q e u ∧
                      Joint.ap_value
                        Q e o u f b
```

### `branch_examples`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_axis`, `branch_single`, `frame_direction`, `Joint.ag_classify`, `Joint.ag_laws`, `Joint.ag_laws.inverse`, `Joint.ag_laws.reversible`, `Joint.am_is_zero`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_unit`, `Joint.am_zero_left`, `Joint.an_axis`, `Joint.an_fixed`, `Joint.an_group`, `Joint.ap_compat`, `Joint.ap_coordinates`, `Joint.ap_unique`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff`, `Iff.mp`, `Iff.mpr`, `Or.elim`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`
- **Shortest path**  `complexity_return` → `branch_examples`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∃ n,
          Profile.IntrinsicSum Q e n o ∧
            (∃ i, Q n i) ∧ ¬∃ t, Q e t ∧ Q n t) ∧
        (∃ x,
            Q e x ∧
              ¬LocalBook.SameRow Q e x ∧
                ∃ t,
                  Q e t ∧
                    Q x t ∧
                      ∀ (u : X), Q e u → Q x u → LocalBook.SameRow Q t u) ∧
          ∃ t u, Q e t ∧ Q e u ∧ ¬LocalBook.SameRow Q t u
```

### `branch_row`

- **Outer binders**  1. `X`, 2. `Q`, 3. `R`, 4. **`r`** (`SameViews`), 5. `x`
- **Proof dependencies beyond the statement**  `And.intro`, `views_reverse`, `views_row`, `views_through`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_match` → `branch_row`

```lean
∀ {X : Type} {Q R : X → X → Prop},
  SameViews
      Q R →
    ∀ (x : X),
      ∃ y,
        (∀ (a : X), R x a ↔ Q y a) ∧
          (∀ (z : X), (∀ (a : X), R x a ↔ Q z a) ↔ LocalBook.SameRow Q y z) ∧
            ∀ (z : X),
              (∀ (a : X), R x a ↔ Q z a) →
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (t : X),
                      ReadThrough
                          Q R S x t ↔
                        S z t
```

### `branch_through`

- **Outer binders**  1. `X`, 2. `Q`, 3. `R`, 4. **`sym`** (`forall`), 5. **`r`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_row`, `views_inverse`, `views_product`, `views_through`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_through`

```lean
∀ {X : Type} {Q R : X → X → Prop},
  (∀ (a b : X), Q a b → Q b a) →
    SameViews
        Q R →
      (∀ (S : X → X → Prop),
          SameViews
              Q S →
            SameViews
              Q
              (ReadThrough
                Q R S)) ∧
        ∃ T,
          SameViews
              Q T ∧
            (∀ (x y : X), (∀ (a : X), R x a ↔ Q y a) ↔ ∀ (a : X), T y a ↔ Q x a) ∧
              (∀ (x : X),
                  ∃ y,
                    (∀ (a : X), R x a ↔ Q y a) ∧
                      (∀ (z : X),
                          (∀ (a : X), R x a ↔ Q z a) ↔
                            LocalBook.SameRow Q y z) ∧
                        ∀ (z : X),
                          (∀ (a : X), R x a ↔ Q z a) →
                            ∀ (S : X → X → Prop),
                              SameViews
                                  Q S →
                                ∀ (t : X),
                                  ReadThrough
                                      Q R S x t ↔
                                    S z t) ∧
                ∀ (y : X),
                  ∃ x,
                    (∀ (a : X), T y a ↔ Q x a) ∧
                      (∀ (z : X),
                          (∀ (a : X), T y a ↔ Q z a) ↔
                            LocalBook.SameRow Q x z) ∧
                        ∀ (z : X),
                          (∀ (a : X), T y a ↔ Q z a) →
                            ∀ (S : X → X → Prop),
                              SameViews
                                  Q S →
                                ∀ (t : X),
                                  ReadThrough
                                      Q T S y t ↔
                                    S z t
```

### `branch_second`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `t`, 10. `x`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`xt`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `Profile.IntrinsicSum`, `PlaneFrame`, `branch_entry`, `frame_complete`, `Joint.ag_laws`, `Joint.ag_laws.cancel`, `Joint.ag_laws.reversible`, `Joint.ah_add_right`, `Joint.ah_anisotropic`, `Joint.am_rev`, `Joint.an_group`, `Joint.ap_total`, `Joint.ap_value`, `Joint.ra_origin`, `Joint.wa`, `Profile.ProbeSum`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`
- **Shortest path**  `complexity_return` → `branch_match` → `branch_second`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f t x : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e → Q x t → ∃ u, Q x u ∧ ¬LocalBook.SameRow Q t u
```

### `branch_match`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`r`** (`SameViews`), 13. `x`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_normal`, `branch_pin`, `branch_row`, `branch_second`, `branch_unique`, `Joint.ag_classify`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_match`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        ∀ (x : X),
          ((∀ (i : X), ¬R x i) ∧
              ∀ (y : X), (∀ (i : X), R x i ↔ Q y i) ↔ Concise.NativeIncidencePlane.Origin Q y) ∨
            (∃ s, R x s) ∧
              (∀ (s : X),
                  R x s →
                    (∃ t, R x t ∧ ¬LocalBook.SameRow Q s t) ∧
                      ∃ z, Q z s ∧ ¬∀ (i : X), R x i ↔ Q z i) ∧
                ∀ (s t : X),
                  R x s →
                    R x t →
                      ¬LocalBook.SameRow Q s t →
                        (∀ (z : X), (∀ (i : X), R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
                          (∀ (S : X → X → Prop),
                              SameViews
                                  Q S →
                                ∀ (i : X),
                                  ReadThrough
                                      Q R S x i ↔
                                    ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
                            ∃ p a v,
                              (∃ b,
                                  Joint.ap_value
                                      Q e o s p b ∧
                                    Joint.ap_value
                                      Q e o t p b) ∧
                                (∀ (i b : X),
                                    Joint.ap_value
                                        Q e o s i b →
                                      Joint.ap_value
                                          Q e o t i b →
                                        Joint.ap_value
                                          Q e o p i b) ∧
                                  Joint.ap_value
                                      Q e o p p a ∧
                                    ¬LocalBook.SameRow Q a o ∧
                                      Joint.am_mul
                                          Q e o a v p ∧
                                        (∀ (i : X), R x i ↔ Q v i) ∧
                                          ∀ (S : X → X → Prop),
                                            SameViews
                                                Q S →
                                              ∀ (i : X),
                                                ReadThrough
                                                    Q R S x i ↔
                                                  S v i
```

### `branch_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`r`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `ReadThrough`, `branch_row`, `repeat_paired`, `views_paired`, `views_reverse`, `views_row`, `Joint.am_congr`, `Joint.am_of`, `Joint.am_refl`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_scale`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    SameViews
        Q R →
      ∃ a,
        (∀ (t : X), R e t ↔ Q a t) ∧
          ∀ (x y : X),
            (∀ (i : X), R x i ↔ Q y i) ↔
              Joint.am_mul
                Q e o a x y
```

### `branch_level`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `t`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`ee`** (`other`), 14. **`r`** (`SameViews`), 15. **`hit`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `OrbitPlane.Aligned`, `branch_entry`, `branch_scale`, `views_reverse`, `views_row`, `views_through`, `Joint.ad_axis`, `Joint.am_cancel`, `Joint.am_move`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_zero`, `Joint.ap_compat`, `Joint.ap_linear`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.aq_comm`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_level`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f t x : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        R x t →
          ∃ a b,
            Joint.ap_value
                Q e o x t b ∧
              Joint.am_mul
                  Q e o a b e ∧
                ¬LocalBook.SameRow Q b o ∧
                  (∀ (u v : X),
                      R u v ↔
                        Joint.ap_value
                          Q e o u v b) ∧
                    (∀ (u v : X),
                        (∀ (i : X), R u i ↔ Q v i) ↔
                          Joint.am_mul
                            Q e o a u v) ∧
                      (∀ (c : X),
                          Joint.am_mul
                              Q e o c b e →
                            LocalBook.SameRow Q a c) ∧
                        ∀ (u : X),
                          ∃ v,
                            Joint.am_mul
                                Q e o a u v ∧
                              ∀ (S : X → X → Prop),
                                SameViews
                                    Q S →
                                  ∀ (i : X),
                                    ReadThrough
                                        Q R S u i ↔
                                      S v i
```

### `branch_identify`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`r`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `ReadThrough`, `branch_level`, `views_row`, `views_transpose`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.ap_compat`, `Joint.ap_unique`, `Joint.ap_value`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_identify`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∃ t, R e t) ∧
          ∀ (x t : X),
            R x t →
              ∀ (S : X → X → Prop),
                SameViews
                    Q S →
                  (S x t ↔ ∀ (u v : X), R u v ↔ S u v)
```

### `branch_twice`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `S`, 7. `T`, 8. `e`, 9. `o`, 10. `f`, 11. `a`, 12. `x`, 13. `i`, 14. `j`, 15. **`w`** (`Joint.rw_marked`), 16. **`r`** (`SameViews`), 17. **`ea`** (`forall`), 18. **`aa`** (`Joint.am_mul`), 19. **`s`** (`SameViews`), 20. **`xi`** (`Joint.am_mul`), 21. `t`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `branch_scale`, `repeat_paired`, `views_paired`, `views_product`, `views_reverse`, `views_row`, `views_through`, `Joint.ad_axis`, `Joint.am_compose`, `Joint.am_congr`, `Joint.am_move`, `Joint.am_of`, `Joint.am_refl`, `Joint.am_total`, `Joint.pmx_map`, `Joint.raq_cross`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_twice`

```lean
∀ {X : Type} {Q M D P S T : X → X → Prop} {e o f a x i j : X},
  Joint.rw_marked
      Q e o f M D P →
    SameViews
        Q T →
      (∀ (t : X), T e t ↔ Q a t) →
        Joint.am_mul
            Q e o a a x →
          SameViews
              Q S →
            Joint.am_mul
                Q e o x i j →
              ∀ (t : X),
                ReadThrough
                    Q T
                    (ReadThrough
                      Q S T)
                    i t ↔
                  S j t
```

### `branch_square`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `T`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`axis`** (`Contact.A`), 14. **`r`** (`SameViews`), 15. **`ea`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_twice`, `frame_direction`, `frame_directional`, `repeat_paired`, `views_paired`, `views_self`, `Joint.ad_axis`, `Joint.am_closed`, `Joint.am_move`, `Joint.am_of`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_total`, `Joint.ap_sep`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Same`, `Contact.Agree`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Contact.A`, `Iff`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_square`

```lean
∀ {X : Type} {Q M D P T : X → X → Prop} {e o f a x : X},
  Joint.rw_marked
      Q e o f M D P →
    Contact.A Q e x →
      SameViews
          Q T →
        (∀ (t : X), T e t ↔ Q a t) →
          ((∀ (S : X → X → Prop),
              SameViews
                  Q S →
                ∀ (t : X),
                  Contact.A Q e t →
                    (S x t ↔
                      ReadThrough
                        Q T
                        (ReadThrough
                          Q S T)
                        e t)) ↔
            Joint.am_mul
              Q e o a a x)
```

### `branch_other`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `x`, 11. **`w`** (`Joint.rw_marked`), 12. **`aa`** (`Joint.am_mul`), 13. **`live`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `repeat_paired`, `views_table`, `Joint.ad_axis`, `Joint.ag_laws.inverse`, `Joint.am_one_left`, `Joint.am_zero`, `Joint.an_fixed`, `Joint.an_group`, `Joint.an_left`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.rr_square_product`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_other`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_mul
        Q e o a a x →
      ¬LocalBook.SameRow Q x o →
        ∃ b V,
          Profile.IntrinsicSum Q a b o ∧
            ¬LocalBook.SameRow Q a b ∧
              Joint.am_mul
                  Q e o b b x ∧
                SameViews
                    Q V ∧
                  ∀ (t : X), V e t ↔ Q b t
```

### `branch_silent`

- **Outer binders**  1. `X`, 2. `Q`, 3. `S`, 4. `x`, 5. **`s`** (`SameViews`), 6. **`blank`** (`Concise.NativeIncidencePlane.Origin`), 7. `i`
- **Proof dependencies beyond the statement**  `views_reverse`, `views_row`, `views_transpose`, `Exists`, `Exists.casesOn`, `Iff`, `Iff.mp`
- **Statement dependencies**  `SameViews`, `Concise.NativeIncidencePlane.Origin`, `Not`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_silent`

```lean
∀ {X : Type} {Q S : X → X → Prop} {x : X},
  SameViews
      Q S →
    Concise.NativeIncidencePlane.Origin Q x → ∀ (i : X), ¬S x i
```

### `branch_empty`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `T`, 7. `e`, 8. `o`, 9. `f`, 10. `x`, 11. **`w`** (`Joint.rw_marked`), 12. **`axis`** (`Contact.A`), 13. **`empty`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_silent`, `frame_direction`, `frame_directional`, `views_self`, `Joint.am_is_zero`, `Joint.am_star_axis`, `Joint.am_star_zero`, `Joint.ap_sep`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Same`, `Contact.Agree`, `Exists.casesOn`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_empty`

```lean
∀ {X : Type} {Q M D P T : X → X → Prop} {e o f x : X},
  Joint.rw_marked
      Q e o f M D P →
    Contact.A Q e x →
      (∀ (i j : X), ¬T i j) →
        ((∀ (S : X → X → Prop),
            SameViews
                Q S →
              ∀ (t : X),
                Contact.A Q e t →
                  (S x t ↔
                    ReadThrough
                      Q T
                      (ReadThrough
                        Q S T)
                      e t)) ↔
          Concise.NativeIncidencePlane.Origin Q x)
```

### `branch_same_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. `a`, 12. `b`, 13. **`w`** (`Joint.rw_marked`), 14. **`r`** (`SameViews`), 15. **`s`** (`SameViews`), 16. **`ea`** (`forall`), 17. **`eb`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.left`, `Profile.Bridge`, `repeat_paired`, `views_paired`, `views_reverse`, `views_row`, `Joint.am_congr`, `Joint.am_mul`, `Joint.am_of`, `Joint.am_refl`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `SameViews`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`
- **Shortest path**  `complexity_return` → `branch_alternatives` → `branch_same_scale`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f a b : X},
  Joint.rw_marked
      Q e o f M D P →
    SameViews
        Q R →
      SameViews
          Q S →
        (∀ (t : X), R e t ↔ Q a t) →
          (∀ (t : X), S e t ↔ Q b t) →
            ((∀ (i j : X), R i j ↔ S i j) ↔ LocalBook.SameRow Q a b)
```

### `branch_alternatives`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `x`, 12. **`axis`** (`Contact.A`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_empty`, `branch_identify`, `branch_other`, `branch_same_scale`, `branch_scale`, `branch_silent`, `branch_square`, `branch_twice`, `frame_direction`, `Joint.ag_laws.cancel`, `Joint.am_is_zero`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_zero`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rr_square_split`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.elim`, `Exists.intro`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.elim`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_alternatives`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ∀ (x : X),
        Contact.A Q e x →
          have returns := fun T =>
            (SameViews
                  Q T ∨
                ∀ (i j : X), ¬T i j) ∧
              ∀ (S : X → X → Prop),
                SameViews
                    Q S →
                  ∀ (t : X),
                    Contact.A Q e t →
                      (S x t ↔
                        ReadThrough
                          Q T
                          (ReadThrough
                            Q S T)
                          e t);
          (∃ T, returns T) →
            (∀ (i : X),
                ∃ j,
                  Joint.am_mul
                      Q e o x i j ∧
                    ∀ (T : X → X → Prop),
                      returns T →
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (t : X),
                              ReadThrough
                                  Q T
                                  (ReadThrough
                                    Q S T)
                                  i t ↔
                                S j t) ∧
              ((Concise.NativeIncidencePlane.Origin Q x ∧
                  ∀ (T : X → X → Prop), returns T ↔ ∀ (i j : X), ¬T i j) ∨
                ¬Concise.NativeIncidencePlane.Origin Q x ∧
                  ∃ T U a b,
                    returns T ∧
                      returns U ∧
                        (∀ (t : X), T e t ↔ Q a t) ∧
                          (∀ (t : X), U e t ↔ Q b t) ∧
                            Profile.IntrinsicSum Q a b o ∧
                              (¬∀ (i j : X), T i j ↔ U i j) ∧
                                ∀ (V : X → X → Prop),
                                  returns V → (∀ (i j : X), T i j ↔ V i j) ∨ ∀ (i j : X), U i j ↔ V i j)
```

### `branch_compact`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`row`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `branch_other`, `repeat_paired`, `views_congr`, `views_paired`, `views_reverse`, `views_row`, `Joint.am_mul`, `Joint.am_of`, `Joint.am_one_left`, `Joint.am_one_live`, `Joint.an_left`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Iff`
- **Shortest path**  `complexity_return` → `branch_unit` → `branch_compact`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (t u : X),
        Profile.IntrinsicSum Q t u o ↔
          ∀ (x : X),
            State.Links
                K t x ↔
              Q u x) →
      SameViews
        Q
        (State.Links
          K)
```

### `branch_unit`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`row`** (`forall`), 15. `T`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_compact`, `branch_empty`, `branch_same_scale`, `branch_scale`, `branch_square`, `branch_twice`, `views_congr`, `views_self`, `Joint.ag_laws.inverse`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.an_left`, `Joint.rr_square_split`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.Row`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_unit`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x y : X),
          Q x y ↔
            State.Links
              L x y) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          ∀ (T : X → X → Prop),
            have face :=
              (∀ (i j : X),
                  T i j ↔
                    State.Links
                      K i j) ∨
                ∀ (i j : X),
                  T i j ↔
                    State.Links
                      L i j;
            (((SameViews
                      Q T ∨
                    ∀ (i j : X), ¬T i j) ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      ∀ (t : X),
                        Contact.A Q e t →
                          (S e t ↔
                            ReadThrough
                              Q T
                              (ReadThrough
                                Q S T)
                              e t)) ↔
                face) ∧
              (face →
                SameViews
                    Q T ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      ∀ (i j : X),
                        ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            i j ↔
                          S i j)
```
